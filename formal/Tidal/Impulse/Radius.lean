import Tidal.Impulse.Jet
import Tidal.Recover.Family

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f h : ℝ → ℝ}
open Landing
def radius (o : Orbit) (κ t : ℝ) := exp (-clock o κ t)
def length (o : Orbit) (t : ℝ) := √(o.e t)
def D (o : Orbit) (t : ℝ) := exp (twist o t)

def cap (o : Orbit) (κ c : ℝ) :=
  1 + o.h o.a + |c| + (o.R o.a+5*o.h o.a)/exp κ + (exp κ*√(o.amp o.a))⁻¹

structure Limit (o : Orbit) (κ c M : ℝ) : Prop where
  one : 1 ≤ M
  energy : o.h o.a ≤ M
  potential : |c| + 3*o.h o.a/exp κ ≤ M
  cone : (o.R o.a+2*o.h o.a)/exp κ ≤ M
  floor : 1 ≤ M*exp κ*√(o.amp o.a)

theorem limit (h : cap o κ c ≤ M) : Limit o κ c M := by
  have hh := o.hpos le_rfl
  have hr := o.rpos le_rfl
  have hp := o.amp_pos le_rfl
  have hk := exp_pos κ
  have he : 0 ≤ (exp κ * √(o.amp o.a))⁻¹ := by positivity
  rw [cap,add_div,mul_div_assoc] at h
  have ht : 0 ≤ o.h o.a/exp κ := by positivity
  have hu : 0 ≤ o.R o.a/exp κ := by positivity
  have hv := abs_nonneg c
  have h₁ : (exp κ*√(o.amp o.a))⁻¹ ≤ M := by linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity),← mul_assoc] at h₁
  refine ⟨by linarith,by linarith,?_,?_,h₁⟩
  · rw [mul_div_assoc]; linarith
  · rw [add_div,mul_div_assoc]; linarith

theorem radius_pos (o : Orbit) (κ t : ℝ) : 0 < radius o κ t := exp_pos _

theorem length_pos (ht : o.a ≤ t) : 0 < length o t :=
  sqrt_pos.mpr ((div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht))

theorem length_sq (ht : o.a ≤ t) : length o t^2 = o.e t :=
  sq_sqrt (sqrt_pos.mp (length_pos ht)).le

theorem split (ht : o.a ≤ t) : length o t*D o t ≤ 2*o.h t := by
  have hn := o.npos ht
  have hp := o.φpos ht
  have hd : D o t = √(o.φ t)/o.n t := by
    rw [D,twist,exp_sub,exp_log hn,← log_sqrt hp.le,exp_log (sqrt_pos.mpr hp)]
  rw [hd,← mul_div_assoc,div_le_iff₀ hn]
  linarith only [o.constraint ht,length_sq ht,sq_sqrt hp.le,
    sq_nonneg (length o t-√(o.φ t)),sq_nonneg (o.n t)]

theorem density (ht : o.a ≤ t) : o.n t * D o t^2 = o.φ t / o.n t := by
  have hn := o.npos ht
  have hp := o.φpos ht
  rw [D,twist,exp_sub,exp_log hn,← log_sqrt hp.le,exp_log (sqrt_pos.mpr hp),
    div_pow,sq_sqrt hp.le]
  field_simp

namespace Limit

theorem min_wave (h : Limit o κ c M) (ht : o.a ≤ t) :
    radius o κ t ≤ M*length o t := by
  have hr := o.rpos ht
  have ha := sqrt_le_sqrt (o.amp_le le_rfl ht)
  have he : √(o.amp t) = length o t/o.R t := by
    rw [Orbit.amp,sqrt_div (sqrt_pos.mp (length_pos ht)).le,sqrt_sq hr.le]; rfl
  have := h.one
  have hu := h.floor.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [he,← mul_div_assoc,le_div_iff₀ hr,one_mul,← Meridian.area ht κ] at hu
  exact le_of_mul_le_mul_right (hu.trans (by ring_nf; exact le_rfl)) (exp_pos κ)

theorem shift (h : Limit o κ c M) (ht : o.a ≤ t) :
    radius o κ t^2 ≤ 4*M^2*o.h t*o.n t := by
  apply (pow_le_pow_left₀ (radius_pos ..).le (h.min_wave ht) 2).trans
  rw [mul_pow,length_sq ht]
  have he : o.e t ≤ 4*o.h t*o.n t := by linarith only [o.constraint ht,o.φpos ht,sq_nonneg (o.n t)]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg M)).trans_eq (by ring)

end Limit

end
end Tidal.Impulse
