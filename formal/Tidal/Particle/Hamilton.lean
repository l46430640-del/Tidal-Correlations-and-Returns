import Tidal.Domain.Signal

open Set Filter Topology Real
namespace Tidal.Particle
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Reduced timelike geodesics. The two Killing momenta and
the constant term c in Q = c+2H-P cos x are parameters.
The moving momentum rho subtracts the connection. Its equation
does not involve the spatial derivatives of the connection. -/

structure Mark where
  c : ℝ
  m : ℝ
  k : ℝ

structure Sky where
  R : ℝ
  s : ℝ
  P : ℝ
  H : ℝ
  φ : ℝ

def back (o : Orbit) (t : ℝ) : Sky := ⟨o.R t,o.s t,o.p t,o.h t,o.φ t⟩
def sky (x : State) : Sky := ⟨State.R x,x 1,x 2,State.h x,State.φ x⟩

namespace Sky

def good (b : Sky) := 0 < b.R ∧ 0 < b.φ
def J (b : Sky) := b.R*sinh b.s
def C (b : Sky) := b.R*cosh b.s
def F (b : Sky) (x : ℝ) := b.R*cone b.s x
def Q (b : Sky) (a : Mark) (x : ℝ) := a.c+2*b.H-b.P*cos x
def L (b : Sky) (a : Mark) (x : ℝ) := a.k-b.Q a x*a.m
def mass (b : Sky) (a : Mark) (x : ℝ) :=
  b.φ*(b.R*b.F x+(a.m*b.F x)^2+b.L a x^2)
def slope (b : Sky) (a : Mark) (x : ℝ) :=
  b.φ*((b.R/2+a.m^2*b.F x)*b.J*sin x-b.L a x*a.m*b.P*sin x)
def W (b : Sky) (a : Mark) (x ρ : ℝ) := √(ρ^2+b.mass a x)
def force (b : Sky) (a : Mark) (x ρ : ℝ) := -b.slope a x / b.W a x ρ

abbrev Plane := Fin 2 → ℝ

def drive (b : Sky) (a : Mark) (p : Plane) : Plane :=
  ![b.R*(p 1/b.W a (p 0) (p 1)), b.R*b.force a (p 0) (p 1)-b.L a (p 0)*b.φ]

theorem sky_good (x : State) : (sky x).good := ⟨exp_pos _,exp_pos _⟩
theorem back_good {o : Orbit} {t : ℝ} (ht : o.a ≤ t) : (back o t).good :=
  ⟨o.rpos ht,o.φpos ht⟩

theorem from_chart {o : Orbit} {t : ℝ} (ht : o.a ≤ t) : sky (State.chart o t) = back o t := by
  rw [sky,Flux.chart_h ht]
  simp only [back,State.chart,State.R,State.φ,Matrix.cons_val,o.area_eq ht,exp_log (o.φpos ht)]

variable {b : Sky} (a : Mark) (x ρ : ℝ)

theorem F_eq (b : Sky) (x : ℝ) : b.F x = b.C-b.J*cos x := by
  unfold F cone C J
  ring

theorem C_eq (b : Sky) : b.C^2 = b.R^2+b.J^2 := by
  unfold C J
  rw [mul_pow,cosh_sq]
  ring

theorem F_pos (h : b.good) : 0 < b.F x := mul_pos h.1 (cone_pos ..)
theorem mass_pos (h : b.good) : 0 < b.mass a x :=
  mul_pos h.2 (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos h.1 (F_pos x h)) (sq_nonneg _)) (sq_nonneg _))
theorem W_pos (h : b.good) : 0 < b.W a x ρ :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (mass_pos a x h))
theorem W_sq (h : b.good) : b.W a x ρ ^ 2 = ρ^2+b.mass a x :=
  sq_sqrt (add_nonneg (sq_nonneg _) (mass_pos a x h).le)

theorem rho_lt (h : b.good) : |ρ| < b.W a x ρ := by
  rw [← sq_lt_sq₀ (abs_nonneg _) (W_pos a x ρ h).le,sq_abs,W_sq a x ρ h]
  exact lt_add_of_pos_right _ (mass_pos a x h)

theorem speed_lt (h : b.good) (p : Plane) : |b.drive a p 0| < b.R := by
  change |b.R*(p 1 / b.W a (p 0) (p 1))| < _
  rw [abs_mul,abs_of_pos h.1,abs_div,abs_of_pos (W_pos _ _ _ h)]
  exact mul_lt_of_lt_one_right h.1
    ((div_lt_one (W_pos _ _ _ h)).mpr (rho_lt _ _ _ h))

theorem mass_x (b : Sky) (a : Mark) (x : ℝ) : HasDerivAt (b.mass a) (2*b.slope a x) x := by
  have hf : HasDerivAt b.F (b.J*sin x) x := by
    simp_rw [show b.F = fun y => b.C-b.J*cos y from funext (b.F_eq)]
    convert! (((hasDerivAt_id' x).cos).const_mul b.J).const_sub b.C using 1
    ring
  have hl : HasDerivAt (b.L a) (-a.m*b.P*sin x) x := by
    convert! (((((hasDerivAt_id' x).cos).const_mul b.P).const_sub
      (a.c+2*b.H)).mul_const a.m).const_sub a.k using 1
    ring
  convert! (((hf.const_mul b.R).add ((hf.const_mul a.m).pow 2)).add
    (hl.pow 2)).const_mul b.φ using 1
  simp only [slope]
  ring

theorem W_x (h : b.good) :
    HasDerivAt (fun y => b.W a y ρ) (b.slope a x / b.W a x ρ) x := by
  have hm := mass_pos a x h
  convert! ((mass_x b a x).const_add (ρ^2)).sqrt (by positivity) using 1
  simp only [W]
  ring

theorem W_ρ (h : b.good) :
    HasDerivAt (b.W a x) (ρ/b.W a x ρ) ρ := by
  have hm := mass_pos a x h
  convert! (((hasDerivAt_id' ρ).pow 2).add_const (b.mass a x)).sqrt
    (by simp only [Pi.pow_apply]; positivity) using 1
  simp only [W,Pi.pow_apply]
  ring

end Sky

end
end Tidal.Particle
