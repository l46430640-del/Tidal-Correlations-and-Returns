import Tidal.Cutoff.Counts
import Tidal.Domain.Signal
import Tidal.Recurrence.Rate

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! One choice of the positive-measure section and one set of
amplitudes, before the positions, velocities, tests, threshold,
units of time or trimming rules are chosen. -/

structure PairData (x y : ℝ) : Prop where
  joint : PairLaw (x,y)
  continuous : Ranks.Resolved (x,y)
  lengths : Trim.Law (x,y)
  left : Watch.Typical x
  right : Watch.Typical y
  returns : Recurrence.Typical (x,y)

theorem pairs : ∀ᵐ p ∂area, PairData p.1 p.2 := by
  filter_upwards [pair_law,Ranks.resolved,Trim.law,Measure.quasiMeasurePreserving_fst.ae
    Watch.typical,Measure.quasiMeasurePreserving_snd.ae Watch.typical,Recurrence.typical]
    with p h₁ h₂ h₃ h₄ h₅ h₆ using ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem both_orders : ∀ᵐ p ∂area, PairData p.1 p.2 ∧ PairData p.2 p.1 := by
  filter_upwards [pairs,Measure.measurePreserving_swap.quasiMeasurePreserving.ae pairs]
    with p h h' using ⟨h,h'⟩

structure Law (x : ℝ) (Y : ℝ → ℝ) (D : Set ℝ) : Prop extends Watch.Shared x Y D where
  measurable : MeasurableSet D
  zero : Y 0 = x
  original : Diagonal x
  perturbed : ∀ ε ∈ D, PairData x (Y ε)
  reverse : ∀ ε ∈ D, PairData (Y ε) x

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}

theorem Law.exists (h : Law x Y D) : ∃ ε ∈ D, PairData x (Y ε) := by
  have := full_neBot h.full
  obtain ⟨ε,hε⟩ := (show ∀ᶠ ε in 𝓝[D] (0:ℝ), ε ∈ D from self_mem_nhdsWithin).exists
  exact ⟨ε,hε,h.perturbed _ hε⟩

def step (D : Set ℝ) (ε : ℝ) := if ε ∈ D then ε else 0
def phases (u : Flux.Base) (l : ℝ) (D : Set ℝ) (ε : ℝ) :=
  Selection.record u (l+step D ε)

variable {δ d σ l : ℝ} {u : Flux.Base}

structure Design (δ d C σ : ℝ) (u : Flux.Base) : Prop extends Prepared δ d C σ u where
  stable : ∀ a : Train, Controlled a C → u 0 = a.T 0 → Cutoff.StableOn a (Data.margin d)

theorem design (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Design δ d C σ u := by
  obtain ⟨d,C,hs⟩ := prepared hδ
  obtain ⟨_,_,_,hh⟩ := hs 0
  obtain ⟨B,hb⟩ := Cutoff.stableOn C hh.arcs.buffer
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,he⟩ := hs (max A B)
  exact ⟨u,σ,(le_max_left _ _).trans hu,he,fun a h ht =>
    hb a h (((le_max_right _ _).trans hu).trans ht.le)⟩

open Selection

structure Choice (C σ : ℝ) (u : Flux.Base) (l : ℝ) (D : Set ℝ) : Prop where
  base : l ∈ selected C σ u
  members : ∀ ε ∈ D, l+ε ∈ selected C σ u
  law : Law (Selection.record u l) (phases u l D) D

theorem Choice.all (h : Choice C σ u l D) (ε : ℝ) : l+step D ε ∈ selected C σ u := by
  unfold step
  split
  · exact h.members _ ‹_›
  simpa using h.base

/-- Any one further condition of full area may be fixed before the
amplitudes or observers are chosen. -/
theorem choices_for (h : Design δ d C σ u) {P : Pair → Prop} (hp : ∀ᵐ p ∂area, P p) :
    ∀ᵐ l ∂volume.restrict (selected C σ u), ∃ D, Choice C σ u l D ∧
      ∀ ε ∈ D, P (Selection.record u l,phases u l D ε) := by
  filter_upwards [h.family.fiber.pull diagonal_matrix,
    Watch.paired h.family.fiber (measurable_record u) (fun _ h₁ _ h₂ => (h.family.bilip h₁ h₂).2)
      (P := fun p => (PairData p.1 p.2 ∧ PairData p.2 p.1) ∧ P p) (both_orders.and hp)]
    with l hl hh
  obtain ⟨hm,D,hD,he,ht⟩ := hh
  have h0 : phases u l D 0 = Selection.record u l := by simp [phases,step]
  have eq (ε) (hε : ε ∈ D) : phases u l D ε = Selection.record u (l+ε) := by simp [phases,step,hε]
  refine ⟨D,⟨hm,fun ε hε => (he ε hε).1,⟨⟨⟨ht.base,ht.positive,ht.full,?_,?_⟩,?_⟩,
    hD,h0,hl,(fun ε hε => (eq _ hε).symm ▸ (he _ hε).2.1.1),
    fun ε hε => (eq _ hε).symm ▸ (he _ hε).2.1.2⟩⟩,
    fun ε hε => (eq _ hε).symm ▸ (he _ hε).2.2⟩
  · filter_upwards [self_mem_nhdsWithin,ht.common] with ε hε hh
    rwa [eq ε hε]
  · intro n
    obtain ⟨η,hη,B,hb,hg⟩ := ht.blocks n
    refine ⟨η,hη,B,hb,?_⟩
    filter_upwards [self_mem_nhdsWithin,hg] with ε hε hh
    rwa [eq ε hε]
  obtain ⟨S,hr,hx,hy⟩ := ht.control
  exact ⟨S,hr,hx,fun ε hε => (eq _ hε).symm ▸ hy _ hε⟩

theorem choices (h : Design δ d C σ u) :
    ∀ᵐ l ∂volume.restrict (selected C σ u), ∃ D, Choice C σ u l D := by
  filter_upwards [choices_for h (P := fun _ => True) (.of_forall fun _ => trivial)]
    with l hl using ⟨_,hl.choose_spec.1⟩

theorem positive_bases (h : Design δ d C σ u) :
    0 < volume {l | ∃ D, Choice C σ u l D} := by
  have he := measure_mono_ae (ae_restrict_iff' (measurable_selected C σ u) |>.mp (choices h))
  exact h.family.positive.trans_le he

end
end Tidal.Letter
