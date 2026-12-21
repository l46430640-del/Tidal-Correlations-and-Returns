import Tidal.Singular.Ray
import Tidal.Singular.Actual

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ} {p : EndData α X}

structure Weighted (s : Scale α) (R : Submodule ℝ X) (p : EndData α X)
    (e : X) (γ : ℝ) (u : α × ℝ → X → State) : Prop where
  data : Margins s R p γ
  axis : e ∈ R
  solution : Family data.band R e (diagonal (p.free e γ)) (source (p.free e γ)) u

def recover (p : EndData α X) (e : X) (γ : ℝ) (u : α × ℝ → X → State)
    (z : α × ℝ) (x : X) := (p.free e γ z x).actual (u z x)

def reference (p : EndData α X) (e : X) (z : α × ℝ) (x : X) : State
  | .w => p.g z.1 x
  | .f => p.fLine z x
  | .d => p.dLine z x
  | .l => p.l z.1 x
  | .m => p.m z.1 x
  | .s => p.sLine e z x
  | .p => 0

theorem Margins.choose [FiniteDimensional ℂ X] (h : Margins s R p γ)
    (he : e ∈ R) (hen : ‖e‖ ≤ 1) : ∃ u, Weighted s R p e γ u := by
  obtain ⟨u,hu⟩ := h.solve he hen
  exact ⟨u,h,he,hu⟩

namespace Weighted
variable (q : Weighted s R p e γ u)
include q

theorem correction (i : Slot) : Mild q.data.band R (fun z x => u z x i) :=
  (q.solution.fast i).mild

theorem rate (i : Slot) : Time q.data.band (fun z x => u z x i)
    (fun z x => (p.free e γ z x).du (u z x) (jet e u z x) i) := q.solution.component i

theorem rhoT : Time (X := X) q.data.band (fun z _ => Complex.exp (-(γ:ℂ)*z.2))
    (fun z _ => -(γ:ℂ)*Complex.exp (-(γ:ℂ)*z.2)) := by
  apply ((Time.clock.left (-(γ:ℂ))).exp).point
  intro z x
  ring

theorem rhoX : Space q.data.band e (fun z _ => Complex.exp (-(γ:ℂ)*z.2))
    (fun _ _ => 0) := Space.constant _

theorem flux : Fast q.data.band R (fun z x => (p.free e γ z x).ρ * u z x .s) :=
  q.data.rho.mul (q.correction .s)

variable [FiniteDimensional ℂ X]

theorem prepared : Prepared q.data.band R (p.free e γ) := q.data.prepared q.axis

theorem accurate (i : Slot) : Fast q.data.band R
    (fun z x => recover p e γ u z x i - reference p e z x i) := by
  cases i <;> simp only [recover,Free.actual,Free.speed,Free.height,Free.twist,Free.logn,
    Free.momentum,Free.slope,reference,EndData.free,add_sub_cancel_left,sub_zero]
  · simp only [pow_two]
    exact (q.data.rho.mul q.data.rho.mild).mul (q.correction .w)
  · exact q.data.rho.mul (q.correction .f)
  · exact q.data.rho.mul (q.correction .d)
  · exact q.data.rho.mul (q.correction .l)
  · exact q.data.rho.mul (q.correction .m)
  · exact q.flux
  · exact (q.data.rho.mul (q.prepared.pol_small q.correction).mild).mul (q.correction .p)

theorem mild (i : Slot) : Mild q.data.band R (fun z x => recover p e γ u z x i) := by
  cases i with
  | w => exact q.prepared.speed q.correction
  | f => exact q.prepared.height q.correction
  | d => exact q.prepared.twist q.correction
  | l => exact q.prepared.logn q.correction
  | m => exact q.prepared.momentum q.correction
  | s => exact q.prepared.slope q.correction
  | p => exact ((q.data.rho.mul (q.prepared.pol_small q.correction).mild).mul
      (q.correction .p)).mild

end Weighted

end
end Tidal.Singular
