import Tidal.Tube.Derivative

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Parameterize the endpoints of a small vertical slice by signed
residual. No uniform size for this neighborhood is needed. -/

def level (x : ℝ) := Function.invFunOn (F x) J

variable {x : ℝ}

theorem increasing (hx : x ∈ J) : StrictMonoOn (F x) J := by
  intro y hy z hz h
  linarith only [vertical hx hy hz h.le,h]

theorem continuous (x : ℝ) : ContinuousOn (F x) J := by
  have h : ContinuousOn E J := fun y hy => (deriv_late hy).continuousAt.continuousWithinAt
  unfold F Calibration.residual root
  fun_prop (disch := norm_num)

theorem level_zero (hx : x ∈ J) : level x 0 = x := by
  rw [← diagonal hx]
  exact (increasing hx).injOn.leftInvOn_invFunOn hx

theorem solves (hx : x ∈ J) :
    ∀ᶠ t in 𝓝 0, level x t ∈ J ∧ F x (level x t) = t := by
  obtain ⟨a,ha,hal⟩ := exists_between hx.1
  obtain ⟨b,hbl,hb⟩ := exists_between hx.2
  have hsub : Icc a b ⊆ J := fun y hy => ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
  have hm := increasing hx
  have h₁ := (hm ⟨ha,hal.trans hx.2⟩ hx hal).trans_eq (diagonal hx)
  have h₂ := (diagonal hx).symm.trans_lt (hm hx ⟨hx.1.trans hbl,hb⟩ hbl)
  filter_upwards [Ioo_mem_nhds h₁ h₂] with t ht
  apply Function.invFunOn_pos
  exact image_mono hsub
    (intermediate_value_Icc (hal.trans hbl).le ((continuous x).mono hsub)
      (Ioo_subset_Icc_self ht))

theorem level_continuous (hx : x ∈ J) : ContinuousAt (level x) 0 := by
  rw [ContinuousAt,level_zero hx,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) by simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs)
  filter_upwards [solves hx] with t ht
  have h := inverse hx hx ht.1
  rw [ht.2,diagonal hx,sub_zero] at h
  rw [Real.norm_eq_abs]
  linarith only [h,abs_nonneg t]

theorem level_deriv (hx : x ∈ J) :
    HasDerivAt (level x) (speed x)⁻¹ 0 :=
  HasDerivAt.of_local_left_inverse (level_continuous hx)
    (by rw [level_zero hx]; exact derivative hx) (speed_pos hx).ne' ((solves hx).mono fun _ h => h.2)

end
end Tidal.Tube
