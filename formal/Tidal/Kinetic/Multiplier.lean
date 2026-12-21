import Tidal.Kinetic.Slope

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

theorem Critical.range (h : Critical q) (hl : -q ≤ x) (hu : x < 1) :
    0 ≤ profile q x ∧ profile q x ≤ 1 := by
  have hd {r : ℝ} (hr : r ∈ Icc (-q) x) : r ∈ Ioo (-1:ℝ) 1 :=
    ⟨h.neg.1.trans_le hr.1,hr.2.trans_lt hu⟩
  have hu' := deriv_compare (f := profile q) (g := fun y => y/2) hl fun y hy =>
    ⟨_,_,dprofile (hd hy) _,(hasDerivAt_id' y).div_const 2,(h.bounds hy.1 (hy.2.trans_lt hu)).2⟩
  have hl' := increasing (f := profile q) (a := -q) (b := x)
    (fun _ hy => ⟨_,dprofile (hd hy) _,(h.bounds hy.1 (hy.2.trans_lt hu)).1⟩)
    (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl
  exact ⟨h.starts.1.symm.trans_le hl',by linarith only [h.starts.1,hu',hu,h.small]⟩

theorem Critical.weight (h : Critical q) (hl : -q ≤ x) (hu : x < 1) :
    x*slope q x ≤ profile q x := by
  rcases le_or_gt x 0 with hm|hm
  · exact (mul_nonpos_of_nonpos_of_nonneg hm (h.bounds hl hu).1).trans (h.range hl hu).1
  · have hr := root_pos (x := x) ⟨neg_one_lt_zero.trans hm,hu⟩
    rw [profile]
    linarith only [mul_le_mul_of_nonneg_left (h.bounds hl hu).2 hm.le,
      div_nonneg (mul_nonneg h.gap.le (arccos_nonneg x)) hr.le]

def clipped (q x : ℝ) := if x < 1 then profile q (max (-q) x) else 0

theorem Critical.clip (h : Critical q) (x : ℝ) :
    0 ≤ clipped q x ∧ clipped q x ≤ 1 := by
  unfold clipped
  split
  · exact h.range (le_max_left ..) (max_lt h.neg.2 ‹x < 1›)
  · exact ⟨le_rfl,zero_le_one⟩

theorem Critical.off (h : Critical q) (hx : x ≤ -q) : clipped q x = 0 := by
  rw [clipped,if_pos (hx.trans_lt h.neg.2),max_eq_left hx,h.starts.1]

theorem Critical.cont (h : Critical q) (hu : x < 1) : ContinuousAt (clipped q) x := by
  have he : clipped q =ᶠ[𝓝 x] profile q ∘ (fun z => max (-q) z) :=
    (eventually_lt_nhds hu).mono fun _ hi => if_pos hi
  have hh : max (-q) x ∈ Ioo (-1:ℝ) 1 :=
    ⟨h.neg.1.trans_le (le_max_left ..),max_lt h.neg.2 hu⟩
  exact ((dprofile hh q).continuousAt.comp (continuousAt_const.max (continuousAt_id' x))).congr he.symm

theorem Critical.unclipped (h : Critical q) (hl : -q < x) (hu : x < 1) :
    HasDerivAt (clipped q) (slope q x) x := by
  have hx := h.neg.1.trans hl
  apply (dprofile ⟨hx,hu⟩ q).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hl,eventually_lt_nhds hu] with y hy hz
  rw [clipped,if_pos hz,max_eq_right hy.le]

end
end Tidal.Kinetic
