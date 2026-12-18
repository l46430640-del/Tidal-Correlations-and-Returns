import Tidal.Generic.Sections

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! The first complete era is typical on a common set of radial
data. The choice of a tail need not depend on an observer. -/

structure Standard (z : ℝ) : Prop where
  diagonal : Diagonal z
  individual : Trim.Individual z
  pairs : ∀ᵐ y ∂Tidal.phase, PairData z y

theorem standard : ∀ᵐ z ∂Tidal.phase, Standard z := by
  filter_upwards [diagonal_matrix,Trim.individual,Measure.ae_ae_of_ae_prod Letter.pairs]
    with z h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

theorem Standard.exists_pair {z : ℝ} (h : Standard z) : ∃ y, PairData z y := by
  have : NeZero Tidal.phase := ⟨by
    intro he
    have hi := congrArg (fun μ : Measure ℝ => μ (Ioo 0 1)) he
    simp [Tidal.phase] at hi⟩
  exact h.pairs.exists

structure Station (x : State) (C t : ℝ) (u : Base) (σ l : ℝ) : Prop where
  after : 1 ≤ t
  same : flow t x = datum u l
  family : Family C σ u
  member : l ∈ selected C σ u
  law : Standard (Selection.record u l)

def Recurs (x : State) (C : ℝ) :=
  ∀ L : ℝ, ∃ t u σ l, L ≤ t ∧ L ≤ u 0 ∧ Station x C t u σ l

theorem often {x : State} (hx : Active x)
    (hp : TypicalTail (fun z => Visit z ∧ Standard (gaussMap z)) x)
    (hf : ∀ C : ℕ, ∀ t ≥ 1, flow t x 1 = 0 → Population C (flow t x)) :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ Recurs x C := by
  obtain ⟨C,hC,h⟩ := hp
  refine ⟨C,hC,fun L => ?_⟩
  obtain ⟨b,hb⟩ := eventually_atTop.1
    (h.and ((diverge hx).eventually (eventually_ge_atTop L)))
  obtain ⟨v,hv,hz⟩ := later_zero hx (max b (max 1 L))
  obtain ⟨hv,hh⟩ := max_le_iff.mp hv
  obtain ⟨hv₁,hv₂⟩ := max_le_iff.mp hh
  obtain ⟨⟨hd,ht,hr⟩,_⟩ := hb v hv
  obtain ⟨s,hs,hz',hw⟩ := hit hd hz ht (hr hz).1
  rw [← flow_add x hs (zero_le_one.trans hv₁)] at hz' hw
  obtain ⟨⟨hd,ht,hr⟩,hL⟩ := hb (s+v) (by linarith)
  have ha : 1 ≤ s+v := by linarith
  obtain ⟨u,σ,l,he,hf,hl⟩ := hf C _ ha hz' hd hw ht
  refine ⟨s+v,u,σ,l,by linarith,?_,ha,he,hf,hl,?_⟩
  · rwa [he] at hL
  have hr' := (hr hz').2
  rw [he] at hr'
  exact hr'

theorem active (T : ℝ) : ∀ᵐ v ∂volume, Active (initial T v) := by
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hh : ∀ᵐ v : Screen ∂volume, v 1 ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) 1).ae hn
  filter_upwards [hh] with v hv
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg _)

theorem recurrent (T : ℝ) : ∀ᵐ v ∂volume, 0 < v 2 →
    Active (initial T v) ∧ ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ Recurs (initial T v) C := by
  have hg : ∀ᵐ z ∂Tidal.phase, Standard (gaussMap z) :=
    volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
      (measurePreserving_gaussMap.quasiMeasurePreserving.ae
        (gaussMeasure_absolutelyContinuous.ae_le standard))
  have hh : ∀ᵐ s ∂volume, Active (fill 0 T s) → ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ Recurs (fill 0 T s) C := by
    filter_upwards [transfer (visit_ae.and hg) T,
      ae_all_iff.mpr fun C : ℕ => later_hits T (populated C)] with s hs hf hx
    exact often hx (hs hx) hf
  filter_upwards [active T,change_density (T := T)
    (P := fun x => Active x → ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ Recurs x C) hh] with v ha hr hv using ⟨ha,hr hv ha⟩

end
end Tidal.Generic
