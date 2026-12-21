import Tidal.Impulse.Radius

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f h : ℝ → ℝ}
open Landing

def polar (o : Orbit) (κ θ t x : ℝ) :=
  Frame.cone (o.s t) (θ+exp κ*x)
def cone (o : Orbit) (κ θ t x : ℝ) := radius o κ t*polar o κ θ t x
def root (o : Orbit) (κ θ t x : ℝ) := radius o κ t*√(polar o κ θ t x)
def shear (o : Orbit) (κ c θ t x : ℝ) := potential o (exp κ) c t (θ+exp κ*x)

theorem cone_deriv (ht : o.a ≤ t) (κ θ x : ℝ) :
    HasDerivAt (cone o κ θ t) (o.j t*sin (θ+exp κ*x)) x := by
  apply ((Frame.dcone (hasDerivAt_const x (o.s t)) (Collar.angle_deriv θ (exp κ) x)).const_mul
    (radius o κ t)).congr_deriv
  rw [Turn.Orbit.j,← Meridian.area ht κ,radius]; ring

theorem root_deriv (ht : o.a ≤ t) (κ θ x : ℝ) :
    HasDerivAt (root o κ θ t)
      (o.j t*(sin (θ+exp κ*x)/√(polar o κ θ t x))/2) x := by
  have hp : 0 < polar o κ θ t x := Frame.cone_pos ..
  apply (((Frame.dcone (hasDerivAt_const x (o.s t)) (Collar.angle_deriv θ (exp κ) x)).sqrt
    hp.ne').const_mul (radius o κ t)).congr_deriv
  rw [Turn.Orbit.j,← Meridian.area ht κ,radius,polar]; ring

theorem axial (s θ : ℝ) : |sin θ/√(Frame.cone s θ)| ≤ 1 := by
  have hh := Frame.spin_le s θ
  have hp := Frame.cone_pos s θ
  rw [Frame.spin,abs_div,abs_of_pos hp,div_le_one hp] at hh
  rw [abs_div,abs_of_pos (sqrt_pos.mpr hp),div_le_one (sqrt_pos.mpr hp),
    le_sqrt (abs_nonneg _) hp.le,sq]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hh

theorem energy (ht : o.a ≤ t) : |o.p t| ≤ length o t ∧ |o.j t| ≤ length o t := by
  rw [← sq_le_sq₀ (abs_nonneg _) (length_pos ht).le,
    ← sq_le_sq₀ (abs_nonneg _) (length_pos ht).le,length_sq ht,sq_abs,sq_abs,Orbit.e]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),le_add_of_nonneg_left (sq_nonneg _)⟩

namespace Limit
variable (h₀ : Limit o κ c M) (ht : o.a ≤ t)
include h₀ ht

theorem size (θ x : ℝ) : Impulse.cone o κ θ t x ≤ M := by
  have he : Impulse.cone o κ θ t x = (o.R t*cosh (o.s t)-o.j t*cos (θ+exp κ*x))/exp κ := by
    rw [Impulse.cone,polar,Frame.cone,Orbit.j,← Meridian.area ht κ,radius]
    field_simp
  obtain ⟨hc,hj,_⟩ := Recover.radial_bound ht
  rw [he]
  apply le_trans _ h₀.cone
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  have hu := abs_mul (o.j t) (cos (θ+exp κ*x))
  have hh := (mul_le_of_le_one_right (abs_nonneg (o.j t)) (abs_cos_le_one (θ+exp κ*x))).trans hj
  linarith only [hu,hh,neg_le_abs (o.j t*cos (θ+exp κ*x)),hc,le_abs_self (o.R t*cosh (o.s t))]

theorem radius_le : radius o κ t ≤ M := by
  rw [radius,← mul_div_cancel_right₀ (exp (-clock o κ t)) (exp_pos κ).ne',Meridian.area ht κ]
  exact (div_le_div_of_nonneg_right ((o.R_le le_rfl ht).trans
    (le_add_of_nonneg_right (mul_nonneg two_pos.le (o.hpos le_rfl).le))) (exp_pos _).le).trans h₀.cone

end Limit

end
end Tidal.Impulse
