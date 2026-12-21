import Tidal.Transits.Strip

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Sheets

theorem Span.sandwich (h : Span a i γ δ) (hr : 1/2 < a.r i) (ht : t ∈ strip a γ i) :
    Pulse.zone (origin a i) (body a γ t) ∧ 0 ≤ signal (body a γ t) := by
  have hp := h.negative
  have he := h.positive hr
  have hi := holds ht
  obtain ⟨v,_,hl,h₁⟩ := h.connect hi hp.1
  obtain ⟨w,_,hu,h₂⟩ := h.connect hi he.1
  have hh := first_half h₁ ⟨hp.1,by rw [body,hl]; exact hp.2⟩ hi ht.1
  have hh' := second_half h₂ ⟨he.1,by rw [body,hu]; exact he.2⟩ hi ht.2
  simp only [Pulse.gauge,body,mark,line_origin] at hh hh'
  exact ⟨⟨hh.1,Or.inr ⟨hr,hh'.1⟩⟩,(le_total _ _).elim hh.2 hh'.2⟩

theorem Span.initial (h : Span a i γ δ) :
    Pulse.zone (origin a i) (body a γ (hit a γ false i)) ∧
      0 ≤ signal (body a γ (hit a γ false i)) := by
  have hp := h.negative
  obtain ⟨v,_,_,hv⟩ := h.connect hp.1 hp.1
  obtain ⟨_,_,_,_,hl,hu⟩ := hv.at_pass hp.1 (by rw [body,line_origin]; exact hp.2)
  rw [body,line_origin] at hl hu
  exact ⟨⟨hl.le,.inl hu.le⟩,(Pulse.zero hp.2.1).ge⟩

theorem localize (ha : Controlled a C) (h : Path a.o γ δ) :
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, event (body a γ t) → Window a i t C := by
  obtain ⟨A,hA⟩ := scan_late (scan_window C h.margin)
  filter_upwards [spans h ha,(a.diverges.comp (tendsto_sub_atTop_nat 1)).eventually
    (eventually_ge_atTop A)] with i hi hh t ht he
  exact hA ⟨a,i,ha,t,γ t,ht,hi.stays _ ht⟩ hh he

end
end Tidal.Transits
