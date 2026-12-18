import Tidal.Echo.Station
import Tidal.Echo.Outcomes

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical ENNReal

open Letter (Ready)
open Selection (selected record measurable_record)

variable {δ d C σ l : ℝ} {E : Set ℝ} {u : Flux.Base} {w : ℕ → ℕ → ℝ}

def Available (δ d C σ : ℝ) (u : Flux.Base) (w : ℕ → ℕ → ℝ) (E : Set ℝ) :=
  ∀ m ∈ E, ∃ D, ∀ c, ∃ q : Letter.Family δ d C σ m c u D, q.Complete w

theorem Available.base (hu : Available δ d C σ u w E) (l : ℝ) (hl : l ∈ E) :
    Crossover.Base (record u l) := by
  obtain ⟨D,hD⟩ := hu l hl
  obtain ⟨q,_⟩ := hD 0
  exact q.selection.law.base

theorem Available.family (hu : Available δ d C σ u w E) (he : E.Nonempty) :
    Selection.Family C σ u := by
  obtain ⟨l,hl⟩ := he
  obtain ⟨D,hD⟩ := hu l hl
  obtain ⟨q,_⟩ := hD 0
  exact q.setup.family

theorem Available.network (hu : Available δ d C σ u w E) (hr : Ready (u 0) C d)
    (l : ℝ) (hl : l ∈ E) :
    ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
      ∀ c, ∃ p : Letter.Family δ d C σ l c u D, p.Complete w ∧ Network p E := by
  obtain ⟨D,hD⟩ := hu l hl
  obtain ⟨p,_⟩ := hD 0
  have law := p.selection.law
  refine ⟨D,law.measurable,law.positive,law.full,fun c => ?_⟩
  obtain ⟨q,hq⟩ := hD c
  refine ⟨q,hq,Echo.network hq hr fun m hm => ?_⟩
  obtain ⟨D',hD'⟩ := hu m hm
  exact ⟨D',hD' c⟩

theorem Available.outcomes (hu : Available δ d C σ u w E) (hs : E ⊆ selected C σ u)
    (hc : IsCompact E) (ht : Thick E) (hp : 0 < volume E) :
    ∀ᵐ x ∂volume.restrict E,
      (∀ᵐ y ∂volume.restrict E, Letter.PairData (record u x) (record u y)) ∧
      Outcomes E x (Letter.bits (record u x)) (digit (record u x))
        (fun y => Letter.bits (record u y)) (fun y => digit (record u y)) := by
  have h := hu.family (nonempty_of_measure_ne_zero hp.ne')
  have h₁ : Fiber E (record u) (4*(u 0)^6) :=
    ⟨hc.measurableSet,(measurable_record u).aemeasurable,fun _ hx => h.fiber.image _ (hs hx),
      h.fiber.constant,fun _ hx _ hy => h.fiber.lower _ (hs hx) _ (hs hy)⟩
  have h₂ : ContinuousOn (record u) E := by
    apply LipschitzOnWith.continuousOn (K := (16*(4*(u 0)^3+1)).toNNReal)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (h.bilip (hs hx) (hs hy)).2.trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
  filter_upwards [alternatives h₁ (measurable_record _) hc ht h₂ hu.base,
    ae_restrict_mem hc.measurableSet] with x hx he
  exact ⟨hx.product,Echo.outcomes hx he hc h₁ h₂ hu.base⟩

end
end Tidal.Echo
