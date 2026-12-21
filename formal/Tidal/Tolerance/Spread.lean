import Tidal.Dial.Gaps
import Tidal.Dial.Moments

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tolerance
noncomputable section
open scoped NNReal

open Real Turn Tides Optics Letter
open scoped Classical Matrix
variable {M N : Mat} {s m l x y z q F P d : ℝ}

/-- Extremal root separation controls the quadratic invariant. -/
theorem spread (h : 1 < Dial.q M) :
    5/3*(Dial.large M-Dial.small M) ≤ ‖Precision.invariant M‖ ∧
    ‖Precision.invariant M‖ ≤ 2*(Dial.large M-Dial.small M) := by
  obtain ⟨u,v,w,hs⟩ := Spectral.sorted (Dial.I M) (Dial.J M)
  have he := gaps M h
  rw [gapSum,middle_sorted M h hs,(Dial.ordered hs).1,(Dial.ordered hs).2] at he
  rw [(Dial.ordered hs).1,(Dial.ordered hs).2]
  have h₁ := pow_le_pow_left₀ (norm_nonneg v) hs.lower 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg u) hs.upper 2
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    linarith only [he,sq_nonneg (‖w‖^2-2*‖u‖^2+‖v‖^2),sq_nonneg (‖w‖^2-‖v‖^2)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg two_pos.le (sub_nonneg.mpr (h₁.trans h₂)))
  linarith only [he,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]

theorem circle (h : 1 < Dial.q M) :
    0 < Dial.small M ∧ Dial.large M = Dial.small M*Dial.q M^2 := by
  obtain ⟨u,v,w,hs⟩ := Spectral.sorted (Dial.I M) (Dial.J M)
  have hl : 0 < Dial.small M := by
    refine lt_of_le_of_ne ((Dial.ordered hs).1.symm ▸ sq_nonneg _) ?_
    intro he
    norm_num [Dial.q,← he] at h
  have hu : 0 ≤ Dial.large M := by rw [(Dial.ordered hs).2]; positivity
  exact ⟨hl,by rw [Dial.q,sq_sqrt (div_nonneg hu hl.le),mul_div_cancel₀ _ hl.ne']⟩

theorem energy (h : Dial.q M ∈ Ioo (1:ℝ) 2) :
    Dial.small M*(Dial.q M+1) ≤ power M := by
  obtain ⟨u,v,w,hs⟩ := Spectral.sorted (Dial.I M) (Dial.J M)
  have hh : 3*(‖v‖ * ‖v‖ * ‖w‖) ≤ weight M^3 := by
    have he := congrArg norm hs.prod
    rw [Dial.J,norm_div,norm_mul,norm_mul,Complex.norm_ofNat] at he
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.lower (norm_nonneg v))
      (norm_nonneg w)
    linarith only [hl,he,Precision.cubic_bound M]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Precision.pos _)
  have ht : 9*Dial.small M^2*Dial.large M ≤ power M^3 := by
    have hu := pow_le_pow_left₀ (by positivity) hh 2
    rw [(Dial.ordered hs).1,(Dial.ordered hs).2,← Precision.square]
    linarith only [hu]
  rw [(circle h.1).2] at ht
  have hb : (Dial.q M+1)^3 ≤ 9*Dial.q M^2 := by
    have h₁ := sub_nonneg.mpr h.1.le
    have h₂ := sub_nonneg.mpr h.2.le
    linarith only [mul_nonneg (sq_nonneg (Dial.q M-1)) h₂,sq_nonneg (Dial.q M-1),h₁]
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (circle h.1).1.le 3)).trans
    (by linarith only [ht])

end
end Tidal.Tolerance
