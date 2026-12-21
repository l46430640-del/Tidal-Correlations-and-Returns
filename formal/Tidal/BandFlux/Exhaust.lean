import Tidal.BandFlux.Layer
import Tidal.Generic.Recurrent

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


theorem enter {c : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ T)
    (h : ∀ t ≥ T, Rough c (flow t (Generic.initial A v)))
    (hv : 0 < v 2) (ha : Active (Generic.initial A v))
    (hk : max (8*c) (max ‖v‖ (flow T (Generic.initial A v) 0)) ≤ C) :
    v ∈ layer A C := by
  simp only [max_le_iff] at hk
  obtain ⟨he,hu,hw⟩ := hk
  refine ⟨hv,fun i => ?_,ha,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v i).trans hu
  intro t ht' hT
  have hl : T ≤ t := by
    by_contra! hh
    exact hT.not_ge (((increasing _).monotoneOn ht' ht hh.le).trans hw)
  have hh := h _ hl
  have hi := zero_lt_one.trans hh.time
  have hj := log_pos hh.time
  exact ⟨hh.energy.trans (div_le_div_of_nonneg_right (by linarith) hi.le),
    hh.twist.trans (by gcongr)⟩

theorem exhaust (A : ℝ) :
    ∀ᵐ v ∂volume, 0 < v 2 → ∀ᶠ k : ℕ in atTop, v ∈ layer A k := by
  filter_upwards [Generic.active A,
    Generic.change_density (T := A) (P := fun x => Active x →
      ∃ c : ℕ, 1 ≤ (c:ℝ) ∧ ∀ᶠ t in atTop, Rough c (flow t x)) (rough_ae A)] with v ha hh hv
  obtain ⟨c,hc,hh⟩ := hh hv ha
  obtain ⟨T,ht⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop (0:ℝ)))
  exact (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max (8*(c:ℝ)) (max ‖v‖ (flow T (Generic.initial A v) 0))))).mono
      fun _ hk => enter hc (ht T le_rfl).2 (fun _ h => (ht _ h).1) hv ha hk

end
end Tidal.BandFlux
