import Tidal.SliceRank.Label
import Tidal.Snapshot.Event

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Geometry Replica
variable {g : Model} {κ c : ℝ}

theorem physical (h : Returns.Initial g o κ c θ) (T : ℝ) :
    ∃ D : Finset (AddCircle g.P), D.card ≤ 6 ∧ ∀ x : ℝ, (x : AddCircle g.P) ∉ D →
      LinearIndependent ℝ ![fderiv ℝ (fun q => (g.scalar q).re) (T,x),
        fderiv ℝ (fun q => (g.scalar q).im) (T,x)] := by
  obtain ⟨w,_,ht,hg⟩ := h.entire (T-1)
  let r := Returns.base w κ c θ
  have hl : ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ),
      Circuit.turn (r.angle x) = Circuit.turn (r.angle y) → (x : AddCircle g.P) = (y : AddCircle g.P) := by
    intro x _ y _ he
    rw [Reference.angle,Reference.angle,Circuit.multiply,Circuit.multiply] at he
    exact (Snapshot.full_turn h.period).mp (mul_left_cancel₀ (Complex.exp_ne_zero _) he)
  obtain ⟨D,hD,he⟩ := cylinder (fun x => (x : AddCircle g.P)) hl ((Returns.represents hg).all (s := g)) le_rfl
    isOpen_univ (ht.trans_lt (sub_lt_self T one_pos))
  exact ⟨D,hD,fun x => he x (mem_univ _)⟩

end
end Tidal.SliceRank
