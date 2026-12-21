import Tidal.Disk.Integrate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window

variable {w : Window} {F G : ℝ → ℝ → X → E} {M N : ℝ} {s t : ℝ} {x : X}

namespace Source

theorem value (h : Source w F M) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    ‖back w F t x‖ ≤ 2*M := by
  have hi := (Clock.integrate_cost (pos.mpr hx)).1
  refine (norm_integral_le_of_norm_le ((hi.mono_set inter_subset_right).const_mul M)
    ?_).trans ?_
  · filter_upwards [ae_restrict_mem (w.measurable t)] with s hs
    exact h.size t ht s hs x (nested (mem_Ioi.mp hs.2).le hx)
  rw [integral_const_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ h.nonneg
  refine (setIntegral_mono_set hi (.of_forall (w.cost_nonneg _))
    (.of_forall inter_subset_right)).trans ?_
  exact Clock.cost_bound (pos.mpr hx) (sub_le_self _ (norm_nonneg _))

theorem endpoint (h : Source w F M) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    ‖back w F t x‖ ≤ M / w.weight t x * w.tail t := by
  have hp := weight_pos hx
  have hm := h.nonneg
  refine (norm_integral_le_of_norm_le
    (w.finite.integrableOn.const_mul (M / w.weight t x)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (w.measurable t)] with s hs
    have hts := (mem_Ioi.mp hs.2).le
    refine (h.size t ht s hs x (nested hts hx)).trans ?_
    rw [cost_eq, div_mul_eq_mul_div, ← mul_div_assoc]
    have hn := w.nonneg s
    gcongr
    exact mono_weight x hts
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set w.finite.integrableOn (.of_forall w.nonneg)
      (.of_forall inter_subset_right)) (by positivity)

theorem estimate [FiniteDimensional ℂ X] (h : Source w F M) :
    Estimate w (back w F) (8*M) := by
  have hm := h.nonneg
  refine ⟨fun _ ht _ hx => (h.value ht hx).trans (by linarith), ?_⟩
  intro t ht x hx
  have hi := (Clock.integrate_slopeCost (pos.mpr hx)).1
  rw [(h.derivative ht hx).fderiv]
  refine (norm_integral_le_of_norm_le ((hi.mono_set inter_subset_right).const_mul (4*M))
    ?_).trans ?_
  · filter_upwards [ae_restrict_mem (w.measurable t)] with s hs
    exact h.gradient ht hs (nested (mem_Ioi.mp hs.2).le hx)
  rw [integral_const_mul, show 8 * M / w.weight t x = 4 * M * (2 / w.weight t x) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (setIntegral_mono_set hi ?_ (.of_forall inter_subset_right)).trans
    (Clock.slopeCost_bound (pos.mpr hx))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact div_nonneg (w.cost_nonneg _ s) (pos.mpr (nested (mem_Ioi.mp hs).le hx)).le

theorem sub (h : Source w F M) (g : Source w G N) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    back w (F-G) t x = back w F t x - back w G t x :=
  integral_sub (h.integral ht hx) (g.integral ht hx)

theorem sub_estimate [FiniteDimensional ℂ X] (h : Source w F M) (g : Source w G N)
    {D : ℝ} (hd : Source w (F-G) D) : Estimate w (back w F - back w G) (8*D) := by
  constructor
  · intro t ht x hx
    change ‖back w F t x - back w G t x‖ ≤ _
    rw [← h.sub g ht hx]
    exact hd.estimate.val t ht x hx
  · intro t ht x hx
    have he : back w (F-G) t =ᶠ[𝓝 x] (back w F - back w G) t :=
      (isOpen_ball.eventually_mem hx).mono fun _ hy => h.sub g ht hy
    rw [← he.fderiv_eq]
    exact hd.estimate.grad t ht x hx

end Source

end
end Tidal.Disk
