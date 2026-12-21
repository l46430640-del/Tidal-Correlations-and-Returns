import Tidal.Projection.Record

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

/-- Positivity also certifies that the formula is defined, including
for measured matrices without the exact tidal symmetries. -/
theorem nearest (ha : 0 < magnitude M) :
    ‖invariant M‖ < power M ∧ third M ≠ 0 ∧ third (foot M) ≠ 0 ∧
      invariant (foot M) = 0 ∧ weight (M-foot M) = radius M*weight M ∧
      ∀ N, invariant N = 0 → weight (M-N) ≤ weight (M-foot M) → N = foot M := by
  have hv : third (foot M) ≠ 0 := fun h => by simp [magnitude,h] at ha
  have he : ‖invariant M‖ < power M := by
    apply (shadow M).lt_of_ne
    intro hs
    have hz : slack M = 0 := by rw [slack,hs,sub_self,sqrt_zero]
    apply hv
    simp [foot,hz,Critical.third]
  have hf : third M ≠ 0 := fun h => by simp [magnitude,h] at ha
  obtain ⟨V,t,_,hn,ht,hu,hd⟩ := project he
  have hp := (norm_nonneg _).trans_lt he
  refine ⟨he,hf,hv,?_⟩
  rw [(restore hn ht hu hp).2]
  refine ⟨hn,size hp (distance hn ht hd),?_⟩
  intro N hq hw
  have hg := gap hn ht N
  rw [hq,norm_zero,mul_zero,add_zero] at hg
  rw [weight,weight,sqrt_le_sqrt_iff (pos _)] at hw
  exact sub_eq_zero.mp (vanishes ((pos _).antisymm'
    (nonpos_of_mul_nonpos_right (hg.trans (sub_nonpos.mpr hw)) (sub_pos.mpr hu))))

end
end Tidal.Projection
