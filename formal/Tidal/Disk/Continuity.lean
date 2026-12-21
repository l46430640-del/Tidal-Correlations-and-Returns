import Tidal.Disk.Estimate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window

variable {w : Window} {F G : ℝ → ℝ → X → E} {M N : ℝ} {s t : ℝ} {x : X}

namespace Source

def cut (w : Window) (F : ℝ → ℝ → X → E) (p : ℝ × X) : ℝ → E :=
  (w.future p.1).indicator (fun s => F p.1 s p.2)

theorem cut_bound (h : Source w F M) {p : ℝ × X} (hp : p ∈ w.region) {a : ℝ}
    (ha : 0 < a) (hd : a ≤ w.d p.1 p.2) (s : ℝ) :
    ‖cut w F p s‖ ≤ M / Real.sqrt a * w.rate s := by
  have hm := h.nonneg
  have hn := w.nonneg s
  unfold cut
  by_cases hs : s ∈ w.future p.1
  · rw [indicator_of_mem hs]
    have hts := (mem_Ioi.mp hs.2).le
    have hx : p.2 ∈ w.disk p.1 := hp.2
    refine (h.size _ hp.1.1 s hs _ (nested hts hx)).trans ?_
    rw [cost_eq, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (hd.trans (mono_d _ hts)))
  · rw [indicator_of_notMem hs, norm_zero]
    positivity

theorem cut_continuous (h : Source w F M) (ht : t ∈ w.times) (hx : x ∈ w.disk t)
    (hs : s ≠ t) : ContinuousWithinAt (fun p => cut w F p s) w.region (t,x) := by
  by_cases hd : s ∈ w.times
  · rcases lt_or_gt_of_ne hs with hl|hl
    · apply continuousWithinAt_const.congr_of_eventuallyEq
      · filter_upwards [continuousWithinAt_fst.eventually (lt_mem_nhds hl)] with p hp
        exact indicator_of_notMem (fun hm : s ∈ w.future p.1 =>
          (mem_Ioi.mp hm.2).not_ge (le_of_lt hp)) _
      · exact indicator_of_notMem (fun hm : s ∈ w.future t =>
          (mem_Ioi.mp hm.2).not_ge hl.le) _
    · have hm : ∀ᶠ p in 𝓝[w.region] (t,x), p ∈ w.times ×ˢ w.disk s := by
        filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.eventually
          (isOpen_ball.mem_nhds (nested hl.le hx))] with p hp hp'
        exact ⟨hp.1.1,hp'⟩
      have hc := (h.start s hd (t,x) ⟨ht,nested hl.le hx⟩).mono_of_mem_nhdsWithin hm
      refine hc.congr_of_eventuallyEq ?_ (indicator_of_mem
        (show s ∈ w.future t from ⟨hd,hl⟩) _)
      filter_upwards [continuousWithinAt_fst.eventually (gt_mem_nhds hl)] with p hp
      exact indicator_of_mem (show s ∈ w.future p.1 from ⟨hd,hp⟩) _
  · have he : (fun p => cut w F p s) = fun _ => (0:E) := by
      funext p
      exact indicator_of_notMem (fun hm : s ∈ w.future p.1 => hd hm.1) _
    rw [he]
    exact continuousWithinAt_const

theorem joint (h : Source w F M) :
    ContinuousOn (Function.uncurry (back w F)) w.region := by
  have he : Function.uncurry (back w F) = fun p => ∫ s, cut w F p s := by
    funext p
    exact (integral_indicator (w.measurable p.1)).symm
  rw [he]
  rintro ⟨t,x⟩ hp
  have ht : t ∈ w.times := hp.1.1
  have hx : x ∈ w.disk t := hp.2
  let a := w.d t x / 2
  have ha := half_pos (pos.mpr hx)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := cut w F) (f := cut w F (t,x)) (fun s => M / Real.sqrt a * w.rate s)
    ?_ ?_ (w.finite.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with p hpp
    exact ((integrable_indicator_iff (w.measurable p.1)).2
      (h.integral hpp.1.1 (show p.2 ∈ w.disk p.1 from hpp.2))).aestronglyMeasurable
  · have hm := w.continuous_d.continuousWithinAt
      (s := w.region) (x := (t,x)) |>.eventually (lt_mem_nhds (half_lt_self (pos.mpr hx)))
    filter_upwards [self_mem_nhdsWithin,hm] with p hpp hp'
    exact .of_forall (h.cut_bound hpp ha (le_of_lt hp'))
  · filter_upwards [volume.ae_ne t] with s hs
    exact (h.cut_continuous ht hx hs).tendsto

theorem regular [FiniteDimensional ℂ X] (h : Source w F M) : Regular w (back w F) :=
  ⟨h.joint, fun _ ht _ hx => (h.derivative ht hx).differentiableAt⟩

end Source

end
end Tidal.Disk
