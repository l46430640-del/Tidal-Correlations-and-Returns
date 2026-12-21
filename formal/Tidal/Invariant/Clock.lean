import Tidal.Invariant.Reserve
import Tidal.Surge.Lifetime

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

/-- An estimate on every slice, even before the first zero.
The factor on the left grows like the amplitude. -/
def gain (D : ℝ) := D^3/((1+D)^2*√(1+D))

theorem high {D : ℝ} (hd : 1 ≤ D) : √D ≤ 8*gain D := by
  have hd' : 0 < D := by linarith
  have h : √(1+D) ≤ 2*√D := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt hd'.le]
    exact ⟨by positivity,by linarith⟩
  rw [gain,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (show 1+D ≤ 2*D by linarith) 2)
      h (by positivity) (by positivity)) (sqrt_nonneg D)).trans_eq
  rw [show √D*((2*D)^2*(2*√D)) = 8*D^2*√D^2 by ring,sq_sqrt hd'.le]
  ring

theorem clock (ht : o.a ≤ t) (θ : ℝ) :
    3*gain (o.amp t) ≤ 2^10*o.h t^8*Surge.reserve o θ t^8*‖scalar o (t,θ)‖^3 := by
  have hf := o.φpos ht
  have hr := o.rpos ht
  have hh := o.hpos ht
  have ha := o.amp_pos ht
  have hl := lapse_pos ht θ
  have hk := geometry ht θ
  have ha' : o.R t^2*o.amp t = o.e t := mul_div_cancel₀ _ (sq_pos_of_pos hr).ne'
  have hc := cube ht θ
  rw [← ha'] at hc
  rw [gain,← mul_div_assoc,div_le_iff₀ (by positivity),Surge.reserve,div_pow]
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2*o.R t^8*o.φ t^2 by positivity)
  linarith only [hc,mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (1+o.amp t)*√(1+o.amp t)*lapse o t θ^8*‖scalar o (t,θ)‖^3 by positivity)]

end
end Tidal.Invariant
