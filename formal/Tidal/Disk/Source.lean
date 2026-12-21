import Tidal.Disk.Regular

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window

/-- A transported inhomogeneity. The first time is held fixed during the
analytic estimate, so the derivative bound includes the propagator. -/
structure Source (w : Window) (F : ℝ → ℝ → X → E) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  slice : ∀ t ∈ w.times, Regular w (F t)
  start : ∀ s ∈ w.times, ContinuousOn (fun p : ℝ × X => F p.1 s p.2) (w.times ×ˢ w.disk s)
  size : ∀ t ∈ w.times, ∀ s ∈ w.future t, ∀ x ∈ w.disk s,
    ‖F t s x‖ ≤ M * w.cost (1-‖x‖) s

variable {w : Window} {F G : ℝ → ℝ → X → E} {M N : ℝ} {s t : ℝ} {x : X}

namespace Source

theorem gradient (h : Source w F M) (ht : t ∈ w.times) (hs : s ∈ w.future t)
    (hx : x ∈ w.disk s) :
    ‖fderiv ℂ (F t s) x‖ ≤ (4 * M) * w.slopeCost (1-‖x‖) s := by
  have hm := h.nonneg
  have hr := pos.mpr hx
  have hn := w.cost_nonneg (1-‖x‖) s
  refine (cauchy (half_pos hr) (by positivity : 0 ≤ 2 * M * w.cost (1-‖x‖) s)
    (fun y hy => (h.slice t ht).diff s hs.1 y (half_inside hx hy)) ?_).trans_eq ?_
  · intro y hy
    have hy' := sphere_subset_closedBall hy
    refine (h.size t ht s hs y (half_inside hx hy')).trans ?_
    rw [cost_eq, cost_eq, mul_comm 2 M, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hm
    rw [← mul_div_assoc, div_le_div_iff₀ (weight_pos (half_inside hx hy')) (weight_pos hx)]
    have hr' := w.nonneg s
    nlinarith [mul_le_mul_of_nonneg_left (half_weight hx hy') hr']
  · rw [slopeCost_eq]
    field_simp
    ring

theorem integral (h : Source w F M) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    IntegrableOn (fun s => F t s x) (w.future t) := by
  have hi := (Clock.integrate_cost (pos.mpr hx)).1
  refine Integrable.mono' ((hi.mono_set inter_subset_right).const_mul M)
    (((h.slice t ht).time hx).aestronglyMeasurable (w.measurable t)) ?_
  filter_upwards [ae_restrict_mem (w.measurable t)] with s hs
  exact h.size t ht s hs x (nested (mem_Ioi.mp hs.2).le hx)

variable [FiniteDimensional ℂ X]

theorem gradient_integral (h : Source w F M) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    IntegrableOn (fun s => fderiv ℂ (F t s) x) (w.future t) := by
  have hi := (Clock.integrate_slopeCost (pos.mpr hx)).1
  refine Integrable.mono' ((hi.mono_set inter_subset_right).const_mul (4*M))
    (((h.slice t ht).gradient_time hx).aestronglyMeasurable (w.measurable t)) ?_
  filter_upwards [ae_restrict_mem (w.measurable t)] with s hs
  exact h.gradient ht hs (nested (mem_Ioi.mp hs.2).le hx)

end Source

def back (w : Window) (F : ℝ → ℝ → X → E) (t : ℝ) (x : X) :=
  ∫ s in w.future t, F t s x

end
end Tidal.Disk
