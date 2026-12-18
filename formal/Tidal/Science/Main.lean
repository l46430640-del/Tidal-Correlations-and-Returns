import Tidal.Science.Pairing
import Tidal.Science.Stability
import Tidal.Science.Invariant

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Selection Data

variable {δ d C σ l c : ℝ} {u : Flux.Base} {D : Set ℝ} {w : ℕ → ℕ → ℝ}

structure Family.Complete (p : Family δ d C σ l c u D) (w : ℕ → ℕ → ℝ) : Prop
    extends p.Census w where
  stable_metric : p.FiniteSlabs
  independent : Letter.independent (p.world 0).g {y : ℝ × ℝ | u 0 < y.1}
  arcs : ∀ ε, let m := Torus.length (p.world ε).regular (Data.area_pos u)
    (1-δ)*m univ < m (Torus.base '' Data.first d ∪ Torus.base '' Data.second d)
  pair : ∀ x ∈ Data.first d, ∀ y ∈ Data.second d, ∀ v t : Particle.Velocity, v.unit → t.unit →
    ∃ (b : Logbook (u 0) C (Selection.record u l))
      (r : ∀ ε, Logbook (u 0) C (phases u l D ε)), p.Pairing w x y v t b r

theorem Family.Census.complete {p : Family δ d C σ l c u D} (z : p.Census w)
    (hr : Ready (u 0) C d)
    (hp : ∀ ε ∈ D, Protected (Selection.record u l,phases u l D ε)) : p.Complete w := by
  refine ⟨z,p.finite_slabs,p.spacetime_rank,p.proper_arcs,?_⟩
  intro x hx y hy v t hv ht
  obtain ⟨b,r,h⟩ := z.observers x hx y hy v t hv ht
  exact ⟨b,r,h.pairing hr hp⟩

/-- One section, then a positive set of base rates, then a common set of
positive changes for every observer pair. The observable tests, clocks,
time units, and triads are chosen last. -/
theorem exists_full_letter_for (hδ : 0 < δ)
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S) ∧ ∀ c, ∃ p : Family δ d C σ l c u D, p.Complete w := by
  obtain ⟨d,C,h⟩ := tidal_advance_for hδ hw protected_ae
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,hd,hr,S,hs,hk,hsub,hv,hl⟩ := h A
  refine ⟨u,σ,hu,hd,hr,S,hs,hk,hsub,hv,fun l hb => ?_⟩
  obtain ⟨D,hm,hp,hf,hp',hc⟩ := hl l hb
  refine ⟨D,hm,hp,hf,fun ε hε => (hp' ε hε).1,fun c => ?_⟩
  obtain ⟨p,hc⟩ := hc c
  exact ⟨p,hc.complete hr fun ε hε => (hp' ε hε).2⟩

theorem exists_full_letter (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S) ∧ ∀ c, ∃ p : Family δ d C σ l c u D, p.Complete (fun j => Recurrence.power j) :=
  exists_full_letter_for hδ (fun _ => Recurrence.power_mem (Nat.cast_nonneg _))

end
end Tidal.Letter
