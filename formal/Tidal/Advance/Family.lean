import Tidal.Advance.Precursor

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data

/-! The negative-axis code starts at launch, including a possible
initial half sweep. It is exact simultaneously for both observers. -/

variable {δ d C σ l c x y : ℝ} {u : Flux.Base} {D : Set ℝ} {w : ℕ → ℕ → ℝ}

theorem Family.Report.warnings {p : Family δ d C σ l c u D} {v t : Particle.Velocity}
    {b : Logbook (u 0) C (Selection.record u l)}
    {r : ∀ ε, Logbook (u 0) C (phases u l D ε)}
    (z : p.Report w x y v t b r) (hr : Ready (u 0) C d) :
    b.Warnings ∧ ∀ ε, (r ε).Warnings :=
  ⟨p.experiment.left_warnings hr z.printed.1,fun ε =>
    p.experiment.right_warnings hr (z.printed.2 ε)⟩

theorem tidal_advance_for (hδ : 0 < δ)
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) {P : Pair → Prop} (hp : ∀ᵐ q ∂Deviation.area, P q) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S ∧ P (Selection.record u l,phases u l D ε)) ∧
          ∀ c, ∃ p : Family δ d C σ l c u D, p.Census w := by
  obtain ⟨d,C,h⟩ := tidal_census_for hδ hw hp
  obtain ⟨_,_,_,hd,_⟩ := h 0
  obtain ⟨B,hB⟩ := eventually_atTop.mp (ready_late C hd)
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,_,hs⟩ := h (max A B)
  exact ⟨u,σ,(le_max_left _ _).trans hu,hd,hB _ ((le_max_right _ _).trans hu),hs⟩

theorem tidal_advance (hδ : 0 < δ)
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S) ∧ ∀ c, ∃ p : Family δ d C σ l c u D, p.Census w := by
  simpa using tidal_advance_for hδ hw (P := fun _ => True) (.of_forall fun _ => trivial)

end
end Tidal.Letter
