import Tidal.Disk.Source

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window

variable {w : Window} {F G : ℝ → ℝ → X → E} {M N : ℝ} {s t : ℝ} {x : X}

/-- Local domination of the differentiated integrand, on a neighborhood of
the specified point independent of the future time. -/
theorem Source.local_gradient (h : Source w F M) (ht : t ∈ w.times) (hs : s ∈ w.future t)
    (hx : x ∈ w.disk t) {y : X} (hy : y ∈ closedBall x (w.d t x/2)) :
    ‖fderiv ℂ (F t s) y‖ ≤ (16 * M) * w.slopeCost (1-‖x‖) s := by
  have hts := (mem_Ioi.mp hs.2).le
  have hx' := nested hts hx
  have hy' := closedBall_subset_closedBall (by gcongr; exact mono_d x hts :
    w.d t x / 2 ≤ w.d s x / 2) hy
  have hy'' := half_inside hx' hy'
  refine (h.gradient ht hs hy'').trans ?_
  have hm := h.nonneg
  have hd := pos.mpr hy''
  have hd' := pos.mpr hx'
  have hq := weight_pos hy''
  have hq' := weight_pos hx'
  have hw := w.nonneg s
  rw [slopeCost_eq, slopeCost_eq, cost_eq, cost_eq, show (16:ℝ) = 4 * (2 * 2) by norm_num]
  calc
    _ ≤ (4 * M) * ((w.rate s / (w.weight s x/2)) / (w.d s x / 2)) := by
      gcongr
      · linarith [half_weight hx' hy']
      · exact half hy'
    _ = _ := by field_simp

variable [FiniteDimensional ℂ X]

theorem Source.derivative (h : Source w F M) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    HasFDerivAt (back w F t) (∫ s in w.future t, fderiv ℂ (F t s) x) x := by
  have hi := (Clock.integrate_slopeCost (pos.mpr hx)).1
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => F t s y) (F' := fun y s => fderiv ℂ (F t s) y)
    (closedBall_mem_nhds x (half_pos (pos.mpr hx))) ?_ (h.integral ht hx)
    (h.gradient_integral ht hx).aestronglyMeasurable ?_
    ((hi.mono_set inter_subset_right).const_mul (16*M)) ?_
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (h.integral ht hy).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (w.measurable t)] with s hs y hy
    exact h.local_gradient ht hs hx hy
  · filter_upwards [ae_restrict_mem (w.measurable t)] with s hs y hy
    exact ((h.slice t ht).diff s hs.1 y
      (nested (mem_Ioi.mp hs.2).le (half_inside hx hy))).hasFDerivAt

end
end Tidal.Disk
