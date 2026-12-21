import Tidal.Returns.Levels

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Tidal.Frame Tides
variable {v L d D τ : ℝ}

open Chronicles Records
variable {J B : Set ℝ} {X M : Bool → ℝ}

def either (s : Model) (X M : Bool → ℝ) :=
  {T | ∃ i, T ∈ uphill s (X i) (M i)}

def select (s : Model) (X M : Bool → ℝ) (T : ℝ) : Bool :=
  if T ∈ uphill s (X false) (M false) then false else true

def combined (s : Model) (X M : Bool → ℝ) (T : ℝ) :=
  pole s (X (select s X M T)) T

theorem match_pair (h : ∀ i, Normal s r (X i)) (M : Bool → ℝ) :
    Match r (Chronicles.union r.o (r.angle ∘ X) (threshold r ∘ M))
      (joined r.o (r.angle ∘ X) (threshold r ∘ M)) (either s X M) (combined s X M) := by
  have hit := eventually_all.mpr (fun i => (level (h i) (M i)).hits)
  constructor
  · filter_upwards [hit] with t ht
    exact exists_congr ht
  filter_upwards [hit,eventually_all.mpr fun i => (level (h i) (M i)).same] with t ht hs
  have he : Chronicles.side r.o (r.angle ∘ X) (threshold r ∘ M) t =
      select s X M (r.clock t) := by
    simp only [Chronicles.side,select,Function.comp_apply,ht]
  rw [joined,combined,he]
  exact hs _

def Interleaves (s : Model) (X M : Bool → ℝ) (a : Shadow.Train) :=
  ∀ᶠ T in atTop, ∃ k : ℕ, ∃ f : ℕ → ℝ, Ordered (either s X M ∩ Ici T) f ∧
    (∀ i c, f i ∈ uphill s (X c) (M c) ↔ c = Polarity.side (Latitude.position a k) i) ∧
    ∀ b < (2:ℝ), ∀ᶠ i in atTop,
      |combined s X M (f i)-Shadow.q a.r (k+i)| ≤ exp (-(b*a.T (k+i)))

theorem alternate {a : Shadow.Train} (h : ∀ i, Normal s r (X i))
    (ha : Alternates a r.o (r.angle ∘ X) (threshold r ∘ M)) :
    Interleaves s X M a := by
  have hm := match_pair h M
  apply forward r
  filter_upwards [ha,hm.late,eventually_all.mpr fun i => (level (h i) (M i)).late]
    with u hu hv hl
  obtain ⟨k,f,hf,hs,hd⟩ := hu
  refine ⟨k,_,ordered hv hf,fun i c => ?_,fun b hb => ?_⟩
  · exact ((hl c).2 (f i) (occurs hf i).2).symm.trans (hs i c)
  filter_upwards [hf.2.1.eventually hm.same,hd b hb] with i hi ht
  rw [Function.comp_apply,← hi]
  exact ht

end
end Tidal.Returns
