import Tidal.Particle.Integrals

open Set Real
namespace Tidal.Particle
open Turn Tidal.Frame Axis

/-! Comparing boosts on a finite radial interval. No direction, angle
or Killing momentum is excluded. -/

private theorem lower {r : Polar} (hr : r.valid) {v : Velocity} (hv : v.unit) :
    -(2*r.H)*v.G^2 ≤ acceleration r.rates v O := by
  have hn : 0 ≤ r.H-r.n :=
    nonneg_of_mul_nonneg_right (by rw [hr.2.1]; positivity) (by linarith [hr.1] : 0 < 4*r.n)
  have hp : 0 < r.H := by linarith [hr.1]
  have hs : r.P^2+r.J^2+r.D^2 ≤ r.H^2 := by
    rw [← hr.2.1]
    nlinarith [sq_nonneg (r.H-2*r.n)]
  have small (x y : ℝ) (hx : x^2 ≤ r.H^2) (hy : y^2 ≤ 1) : |x*y| ≤ r.H := by
    rw [← sq_le_sq₀ (abs_nonneg _) hp.le,sq_abs,mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg x) hy).trans hx
  have hh : r.h^2 ≤ 1 := by nlinarith [hr.2.2]
  have hw := small r.P r.h (by nlinarith) hh
  have ht := small r.J r.h (by nlinarith) hh
  have ha := small r.J r.ζ (by nlinarith) (by nlinarith [hr.2.2])
  have hd : |r.D| ≤ r.H := by rw [← sq_le_sq₀ (abs_nonneg _) hp.le,sq_abs]; nlinarith
  have term {a x : ℝ} (h : |a| ≤ r.H) {y : ℝ} (hx : |x| ≤ y) :
      -(r.H*y) ≤ a*x ∧ a*x ≤ r.H*y := by
    rw [← abs_le,abs_mul]
    exact mul_le_mul h hx (abs_nonneg _) hp.le
  have pair (a b : ℝ) : |a*b| ≤ (a^2+b^2)/2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a+b),sq_nonneg (a-b)]
  have hu := term hw (show |v.x^2-v.y^2-v.b^2| ≤ v.G^2 by
    rw [abs_le,hv.2]; constructor <;> nlinarith)
  have hb := term ha (show |v.G*v.b| ≤ v.G^2 by
    rw [abs_mul,abs_of_pos hv.1,sq]
    exact mul_le_mul_of_nonneg_left (Velocity.spatial hv).2.2.2.le hv.1.le)
  simp [acceleration,contract,gamma,Velocity.atAxis,tr,Polar.rates]
  linarith only [hu.1,hb.2,(term ht (pair v.x v.y)).1,(term hd (pair v.y v.b)).2,
    mul_nonneg hr.1.le (sq_nonneg v.y),mul_nonneg hn (sq_nonneg v.b),
    mul_le_mul_of_nonneg_left (show v.x^2+2*v.y^2+v.b^2 ≤ 2*v.G^2 by
      rw [hv.2]; nlinarith) hp.le]

/-- At each fixed event the launch Lorentz factor grows at most linearly
in the Lorentz factor there. The constant need not be uniform in time. -/
theorem Geodesic.redshift {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
    (h : Geodesic o θ v) {t : ℝ} (ht : 0 ≤ t) :
    (v 0).G ≤ exp (2*o.h 0*t)*(v t).G := by
  have hm := deriv_compare (f := fun s => -(2*o.h 0)*s) (g := fun s => log (v s).G) ht
    (fun s hs => by
      have ha := h.zero.le.trans hs.1
      have hv := h.unit _ hs.1
      refine ⟨_,_,(hasDerivAt_id' s).const_mul _,(h.law s hs.1 O).log hv.1.ne',?_⟩
      simp only [Velocity.atAxis,mul_one,le_div_iff₀ hv.1, mul_assoc,← sq]
      refine le_trans ?_ (lower (pose_valid ha _) hv)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (by
        exact mul_le_mul_of_nonneg_left (o.h_le h.zero.le hs.1) (by norm_num))) (sq_nonneg _))
  rw [← log_le_log_iff (h.unit 0 le_rfl).1 (mul_pos (exp_pos _) (h.unit t ht).1),
    log_mul (exp_pos _).ne' (h.unit t ht).1.ne',log_exp]
  linarith only [hm]

end Tidal.Particle
