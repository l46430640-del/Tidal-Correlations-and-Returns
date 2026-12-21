import Tidal.Landing.Cuts

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {a : Train} {i : ℕ} {C r κ : ℝ} {j : ℕ → ℕ} {x y : ℕ → ℝ}

def remainder (a : Train) (i : ℕ) := a.H (i+1) - a.H i + (a.v i + a.v (i+1))/2

structure Series (a : Train) (j : ℕ → ℕ) (C r : ℝ) : Prop where
  late : a.Late C (3/2)
  top : Tendsto j atTop atTop
  phase : Tendsto (fun l => a.r (j l)) atTop (𝓝 r)
  pos : 0 < r
  short : r < 1/4

namespace Series
variable (h : Series a j C r)
include h

theorem time : Tendsto (fun l => a.T (j l)) atTop atTop := a.diverges.comp h.top

theorem shrink : Tendsto (fun l => a.B (3/2) (j l)) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (h.time.const_mul_atTop (by norm_num : (0:ℝ)<3/2))

theorem height : Tendsto (fun l => a.H (j l)/a.v (j l)) atTop (𝓝 ((1+r^2)/(2*r))) := by
  refine (((h.phase.pow 2).const_add 1).div (h.phase.const_mul 2)
    (mul_ne_zero two_ne_zero h.pos.ne')).congr fun l => ?_
  have hp := a.vpos (j l)
  have hr := (a.observed (j l)).1
  simp only [Pi.div_apply]
  rw [div_eq_div_iff (by positivity) hp.ne']
  have he : 2*a.H (j l)*a.r (j l) = a.v (j l)*(1+a.r (j l)^2) := (phase_eq hp (a.vlt _)).2.2
  linarith only [he]

theorem error : Tendsto (fun l => remainder a (j l)/a.v (j l)) atTop (𝓝 0) := by
  have hv := h.shrink.mul h.height
  rw [zero_mul] at hv
  refine squeeze_zero' (.of_forall fun _ => div_nonneg
    (h.late.bound _).1 (a.vpos _).le) (.of_forall fun l => ?_) hv
  let i := j l
  have hh := (a.vpos i).trans (a.vlt i)
  have he : 12*remainder a i/a.H i ≤ a.B (3/2) i := (h.late.weights i).2
  rw [div_le_iff₀ hh] at he
  change remainder a i/a.v i ≤ a.B (3/2) i * (a.H i/a.v i)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (a.vpos i)]
  have hp : 0 ≤ remainder a i := (h.late.bound i).1
  linarith only [hp,he]

theorem return_speed :
    Tendsto (fun l => a.v (j l+1)/a.v (j l)) atTop (𝓝 (1-r)) := by
  have he := h.error.const_mul 4
  rw [mul_zero] at he
  have hv : Tendsto (fun l => a.v (j l+1)/a.v (j l) - (1-a.r (j l))) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun l => ?_) he
    let i := j l
    rw [sub_zero,Real.norm_eq_abs]
    have hp := a.vpos i
    change |a.v (i+1)/a.v i - (1-a.r i)| ≤ 4*(remainder a i/a.v i)
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,← mul_div_assoc,div_le_div_iff_of_pos_right hp]
    exact (h.late.bound i).2.2.1
  simpa only [zero_add,sub_add_cancel] using hv.add (h.phase.const_sub 1)

theorem return_energy :
    Tendsto (fun l => a.H (j l+1)/a.v (j l)) atTop (𝓝 (((1-r)^2+r^2)/(2*r))) := by
  have he := (h.error.add h.height).sub ((h.return_speed.const_add 1).div_const 2)
  rw [show 0+(1+r^2)/(2*r)-(1+(1-r))/2 = ((1-r)^2+r^2)/(2*r) by
    have := h.pos; field_simp; ring] at he
  refine he.congr fun l => ?_
  have hp := a.vpos (j l)
  unfold remainder
  field_simp
  ring

theorem next :
    Tendsto (fun l => a.r (j l+1)) atTop (𝓝 (r/(1-r))) := by
  have hp := h.pos
  have hl : 0 < 1-r := by linarith [h.short]
  have hd : Tendsto (fun l => defect a.r (j l)) atTop (𝓝 0) := by
    have hs := h.shrink.div_const 2
    rw [zero_div] at hs
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun l => ?_) hs
    rw [sub_zero,Real.norm_eq_abs]
    exact (h.late.weights _).1
  have hv := hd.add (h.phase.div (h.phase.const_sub 1) hl.ne')
  rw [zero_add] at hv
  apply hv.congr'
  filter_upwards [h.phase.eventually (gt_mem_nhds (show r < 1/2 by linarith [h.short]))]
    with l he
  have hu := (a.observed (j l)).1
  have hm : a.r (j l)/(1-a.r (j l)) ≤ (1-a.r (j l))/a.r (j l) := by
    rw [div_le_div_iff₀ (by linarith) hu]
    nlinarith only [he]
  simp only [Pi.div_apply,defect,kasner,min_eq_left hm,sub_add_cancel]

end Series

end
end Tidal.Landing
