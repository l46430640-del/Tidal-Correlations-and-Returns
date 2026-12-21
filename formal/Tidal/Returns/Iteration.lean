import Tidal.Returns.Electric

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

variable {a : Shadow.Train} {N : ℕ → ℕ}

def Resolution (a : Shadow.Train) (k : ℕ) (R : ℕ → ℝ) :=
  ∀ b < (1:ℝ), ∀ᶠ i in atTop, ∀ m n : ℕ, 0 < m → 0 < n →
    (m:ℝ) ≤ exp (b*a.T (k+i)) → (n:ℝ) ≤ exp (b*a.T (k+i)) →
    Pulse.SameSide (R i) (Shadow.q a.r (k+i)) (m/n)

def Iterates (a : Shadow.Train) (k : ℕ) (R : ℕ → ℝ) :=
  ∀ n : ℕ, ∃ b > 0, ∀ᶠ i in atTop,
    |Latitude.advance^[n] (R i) - R (i+n)| ≤ exp (-(b*a.T (k+i)))

theorem Interleaves.read (h : Interleaves s X M a) (e : Origin o C d a z N) :
    ∀ᶠ T in atTop, ∃ k : ℕ, ∃ f : ℕ → ℝ, Ordered (either s X M ∩ Ici T) f ∧
      (∀ i c, f i ∈ uphill s (X c) (M c) ↔ c = Polarity.side (Latitude.position a k) i) ∧
      Resolution a k (combined s X M ∘ f) ∧ Iterates a k (combined s X M ∘ f) := by
  filter_upwards [h.precise] with T ht
  obtain ⟨k,f,R,hf,hs,hr,hp⟩ := ht
  have hv : Tendsto (fun i : ℕ => k+i) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
  refine ⟨k,f,hf,hs,fun b hb => ?_,fun n => ?_⟩
  · filter_upwards [hv.eventually (hp.resolution e.control hb)] with i hi
    simp only [Function.comp_apply,hr]; exact hi
  obtain ⟨b,hb,hq⟩ := hp.accurate.iterate e.control n
  refine ⟨b,hb,?_⟩
  filter_upwards [hv.eventually hq] with i hi
  simp only [Function.comp_apply,hr,← Nat.add_assoc]
  exact hi

end
end Tidal.Returns
