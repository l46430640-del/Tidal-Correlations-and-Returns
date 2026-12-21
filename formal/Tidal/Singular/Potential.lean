import Tidal.Singular.Recover
import Tidal.LocalWave.Potential

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ} {p : EndData α X}

namespace Weighted
variable (q : Weighted s R p e γ u)
include q
variable [FiniteDimensional ℂ X]

theorem polar : Fast q.data.band R (fun z x => recover p e γ u z x .p) :=
  (q.prepared.rho.mul (q.prepared.pol_small q.correction).mild).mul (q.correction .p)

theorem q_flux : Fast q.data.band R (LocalWave.flux (recover p e γ u)) := by
  have hz := (q.prepared.rho.mild.pow 2).mul_fast (q.prepared.pol_small q.correction)
  have he : LocalWave.flux (recover p e γ u) =
      fun z x => (p.free e γ z x).ρ ^ 2 * (p.free e γ z x).pol (u z x) *
        (p.free e γ z x).invn (u z x) * (p.free e γ z x).momentum (u z x) := by
    funext z x
    exact congrArg (fun c => c * (p.free e γ z x).invn (u z x) *
      (p.free e γ z x).momentum (u z x)) ((p.free e γ z x).other_eq (u z x))
  rw [he]
  exact (hz.mul (q.prepared.invn q.correction)).mul (q.prepared.momentum q.correction)

theorem potential (hen : ‖e‖ ≤ 1) :
    ∃ Q, Fast q.data.band R Q ∧ LocalWave.Potential q.data.band R e (recover p e γ u) Q :=
  q.flow.potential_at_infinity q.axis hen (.of_forall fun i => Ici_mem_atTop (p.start i))
    q.q_flux q.polar

end Weighted

end
end Tidal.Singular
