import Tidal.Strip.Conserved
import Tidal.Strip.Extend

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ} {df dg : α × ℝ → X → ℂ}

/-- A scalar primitive vanishing at the terminal endpoint is the
one-equation case of the backward theorem with zero diagonal. -/
theorem Fast.primitive [FiniteDimensional ℂ X] (hf : Fast B R f)
    (he : e ∈ R) (hen : ‖e‖ ≤ 1) :
    ∃ g, Fast B R g ∧ Time B g f ∧
      ∀ᶠ z in (B.space X).l, IsGreatest (B.times z.1.1) z.1.2 → g z.1 z.2 = 0 := by
  let F (z : α × ℝ) (y : X × (Unit → ℂ)) (_ : Unit → ℂ) (_ : Unit) := f z y.1
  have h : System B R 0 F := by
    refine ⟨fun _ => Regular.const rfl,fun _ => .of_forall fun _ => le_rfl,
      .of_forall fun _ => LinearJet.const _, fun _ _ => hf.first⟩
  obtain ⟨u,hu⟩ := h.solve hen he
  refine ⟨fun z x => u z x (),hu.fast (),?_,hu.terminal.mono fun _ hi hb => congrFun (hi hb) ()⟩
  apply (hu.component ()).point
  intro z x
  change 0 * u z x () + f z x = _
  rw [zero_mul,zero_add]

end
end Tidal.Strip
