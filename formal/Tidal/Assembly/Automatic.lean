import Tidal.Assembly.Unscheduled

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell (drifting)

variable {δ d C σ b ε : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R J w : ℕ} {p : ℕ → ℝ}

/-- This rule does not depend on the requested lead or the amplitude. -/
def chime (J R : ℕ) (round : Bool) (p : ℕ → ℝ) :=
  Bell.only R round (fun a => Bell.read J a (p a))

theorem Aligned.chime (h : N.Aligned v) (hs : N.Supplied 0 1 J w p l ε)
    (hu : Bell.Reliable (u 0) C (Data.margin d) 0 1 J) (hR : 1 < R) (round : Bool) :
    N.Unscheduled (Assembly.chime J R round p) R w p l ε := by
  refine ⟨hs.1,hs.2.1,?_⟩
  intro z r t f g i j
  obtain ⟨hx,hy⟩ := h.signals hs.1 z r t f g
  have ht := hs.2.2.timely hu (p := p) le_rfl
    (F := fun a => Grid.read R (p a) round (Scan.phase (f.signal ((N.model z l).world ε).g) a))
    (H := fun a => Grid.read R (p a) round (Scan.phase (g.signal ((N.model z l).world ε).g) a))
    (fun a _ => Grid.rounded hR (hx a) le_rfl round)
    (fun a _ => Grid.rounded hR (hy a) le_rfl round)
  simpa only [Online.Timely,positions,Assembly.chime,Bell.current,Bell.only,Bell.latest] using ht

def Automatic (N : Assembly δ d C σ u S) :=
  ∃ J, ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ b : ℝ, ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
      ∃ V ⊆ N.changes a, MeasurableSet V ∧ RightFull V ∧
        ∀ w, ∀ᶠ ε in 𝓝[V] 0, ∀ R : ℕ, 1 < R → ∀ round, let p := drifting f b
          N.Unscheduled (chime J R round p) R w p a ε

theorem Aligned.automatic (h : N.Aligned v) (hu : N.Universal) : N.Automatic := by
  obtain ⟨J,hJ,_,hj⟩ := hu 0 1 one_pos
  refine ⟨J,?_⟩
  filter_upwards [hj] with l hl
  obtain ⟨hl,hf⟩ := hl
  refine ⟨hl,fun b f he => ?_⟩
  obtain ⟨V,hV,hm,ht,hv⟩ := hf b f he
  refine ⟨V,hV,hm,ht,fun w => ?_⟩
  filter_upwards [hv w] with ε hs _ hR r using h.chime hs hJ hR r

end
end Tidal.Letter.Assembly
