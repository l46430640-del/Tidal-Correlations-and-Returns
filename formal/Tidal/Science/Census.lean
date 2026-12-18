import Tidal.Science.Section
import Tidal.Tube.Critical

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Accidental matches in the same vacuum families, in both directions,
with no new exceptional amplitudes when the observers change. -/

open Tube Selection
variable {δ d C σ l c : ℝ} {u : Flux.Base} {D : Set ℝ} {w : ℕ → ℕ → ℝ}

structure Rates {A x y : ℝ} (b : Logbook A C x) (r : Logbook A C y)
    (w : ℕ → ℕ → ℝ) : Prop where
  divergent : ∀ j, ¬Summable (w j) →
    Tendsto (fun n => (Tube.count b r (w j) n:ℝ)/expected (w j) n) atTop (𝓝 1)
  shrinking : ∀ j, Tendsto (w j) atTop (𝓝 0) → ¬Summable (w j) →
    Tendsto (fun n => (Tube.count b r (w j) n:ℝ)/budget (w j) n) atTop (𝓝 coefficient)
  critical : Tendsto (fun n => (Tube.count b r (Recurrence.power 1) n:ℝ)/log n)
    atTop (𝓝 coefficient)

def TypicalCounts (w : ℕ → ℕ → ℝ) (q : Pair) :=
  Reliable (Recurrence.power 1) q ∧ ∀ j, Reliable (w j) q

theorem typical_counts (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∀ᵐ q ∂area, TypicalCounts w q ∧ TypicalCounts w q.swap := by
  have h : ∀ᵐ q ∂area, TypicalCounts w q :=
    (reliable (Recurrence.power_mem zero_le_one)).and
      (ae_all_iff.mpr fun j => reliable (hw j))
  exact h.and (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

theorem TypicalCounts.rates {A x y : ℝ} (h : TypicalCounts w (x,y))
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) (b : Logbook A C x) (r : Logbook A C y) :
    Rates b r w :=
  ⟨fun j hd => (h.2 j).rate (hw j) b r (expected_grows (hw j) hd),
    fun j => (h.2 j).shrinking (hw j) b r,h.1.logarithmic b r⟩

structure Family.Census (p : Family δ d C σ l c u D) (w : ℕ → ℕ → ℝ) : Prop
    extends p.Result w where
  geometry : p.Geometry
  rates : ∀ ε ∈ D, ∀ (b : Logbook (u 0) C (Selection.record u l))
    (r : Logbook (u 0) C (phases u l D ε)), Rates b r w ∧ Rates r b w

theorem tidal_census_for (hδ : 0 < δ)
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) {P : Pair → Prop} (hp : ∀ᵐ q ∂area, P q) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S ∧ P (Selection.record u l,phases u l D ε)) ∧
          ∀ c, ∃ p : Family δ d C σ l c u D, p.Census w := by
  obtain ⟨d,C,h⟩ := tidal_section_for hδ hw (hp.and (typical_counts hw))
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,ha,hb,S,hs,hk,hc,hv,hS⟩ := h A
  refine ⟨u,σ,ha,hb,S,hs,hk,hc,hv,fun l hl => ?_⟩
  obtain ⟨D,hd,hp,hf,ht,hg⟩ := hS l hl
  refine ⟨D,hd,hp,hf,fun ε hε => ⟨(ht ε hε).1,(ht ε hε).2.1⟩,fun c => ?_⟩
  obtain ⟨p,geo,res⟩ := hg c
  refine ⟨p,res,geo,fun ε hε b r => ?_⟩
  obtain ⟨hr,hh⟩ := (ht ε hε).2.2
  exact ⟨hr.rates hw b r,TypicalCounts.rates (x := phases u l D ε) (y := Selection.record u l)
    hh hw r b⟩

theorem tidal_census (hδ : 0 < δ)
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S) ∧ ∀ c, ∃ p : Family δ d C σ l c u D, p.Census w := by
  simpa using tidal_census_for hδ hw (P := fun _ => True) (.of_forall fun _ => trivial)

end
end Tidal.Letter
