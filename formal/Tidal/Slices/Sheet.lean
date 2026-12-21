import Tidal.Slices.Between

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Slices
noncomputable section
open scoped NNReal

open Real Flux Selection Ribbon
open Turn (State Orbit)
open Generic (Recurs Station Survey Standard)
open scoped ENNReal
variable {T S C D s t r σ l : ℝ} {x y : State} {u : Base} {v : Screen}


def range (C D : ℝ) (u : Base) (σ : ℝ) :=
  selected C σ u ∩ (datum u ⁻¹' (shift 20 ⁻¹' domain D))

def rescale (s : ℝ) (u : Base) : Base := ![u 0+s,exp (-s)*u 1,u 2-2*s]

theorem send (s : ℝ) (u : Base) (l : ℝ) :
    datum (rescale s u) (l-s) = shift s (datum u l) := by
  rw [datum_eq,datum_eq]
  rfl

def High (T : ℝ) := 20 ≤ T ∧ 4 ≤ log T

theorem domain_at (ht : High (x 0)) (hc : 1 ≤ C) (hz : x 1 = 0)
    (h : x ∈ domain C) (k : shift 20 x ∈ domain D) (hs : s ∈ Icc (0:ℝ) 2) :
    shift s x ∈ domain (2*C) := by
  obtain ⟨o,h0,he⟩ := exists_orbit (Selection.active h hz)
  intro t hv
  have hr := mul_nonneg (exp_pos (-s)).le hv
  have hi : x 0 ≤ flow (exp (-s)*t) x 0 := by
    rw [Flux.path h0 he hr,← he]
    exact o.T_le h0.le hr
  obtain ⟨_,hk⟩ := k (exp (-s)*t/exp (-20)) (div_nonneg hr (exp_pos _).le)
  rw [action _ (div_nonneg hr (exp_pos _).le),mul_div_cancel₀ _ (exp_pos _).ne'] at hk
  rw [action s hv]
  exact ⟨show 2 ≤ flow (exp (-s)*t) x 0+s by linarith [ht.1,hs.1],
    between (ht.1.trans hi) (ht.2.trans (log_le_log (by linarith [ht.1]) hi)) hc
      (h _ hr).2 hk hs⟩

theorem accept (ht : High (u 0)) (hc : 1 ≤ C) (h : l ∈ range C D u σ)
    (hs : s ∈ Icc (0:ℝ) 2) : l-s ∈ selected (2*C) σ (rescale s u) := by
  have hi : 0 ≤ σ*(2*Turn.State.n (datum u l)-Turn.State.h (datum u l)) := h.1.1.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [send]
    exact domain_at ht hc rfl h.1.1.1 h.2 hs
  · change 0 ≤ σ*(2*Turn.State.n _-Turn.State.h _)
    rw [send,lapse,energy,mul_left_comm (2:ℝ),← mul_sub,mul_left_comm σ]
    exact mul_nonneg (exp_pos _).le hi
  · change reading _ ∈ window
    rw [send,invariant]
    exact h.1.2

theorem plenty (ht : High (u 0)) (hc : 1 ≤ C) (h : 0 < volume (range C D u σ))
    (hs : s ∈ Icc (0:ℝ) 2) : 0 < volume (selected (2*C) σ (rescale s u)) := by
  rw [← measure_preimage_add_right _ (-s)]
  exact h.trans_le (measure_mono (fun _ hl => accept ht hc hl hs))

end
end Tidal.Slices
