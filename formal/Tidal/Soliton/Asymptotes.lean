import Tidal.Soliton.Comparison
import Tidal.Soliton.Tails

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {s : Scale α} {R : Submodule ℝ X} {e : X} {i : Bool} {a b : α → ℝ}
variable {p : Parameters α X}
open LocalWave (Match fields)
variable {c : Bool} {δ : ℝ}

namespace Parameters
variable (p : Parameters α X)

def baseB (c : Bool) := if c then p.outgoing else p.incoming
def baseD (i c : Bool) := if c then p.after i else p.line i
def jump (c : Bool) (a : α) (x : X) := if c then p.coeff a x / p.j a x else 0

def edge (i c : Bool) (e : X) (z : α × ℝ) (x : X) : State
  | .f => p.baseB c z x
  | .w => face c (p.r z.1 x)
  | .l => p.l z.1 x
  | .m => p.j z.1 x
  | .d => p.baseD i c z x
  | .s => Jets.D e (p.baseB c z) x
  | .p => p.o z.1 x + Jets.D e (p.jump c z.1) x

end Parameters

namespace Good
variable (q : Good B.base R p) (hT : Bounds.Bounded B.scale Prod.snd)
  (t : Tail B p.phase a c δ)
include q hT t

theorem height_error : Accurate B.base R a (fun m => p.height (m,a m))
    (fun m => p.baseB c (m,a m)) := by
  apply (t.roof_error (q.phase hT)).point
  intro m x
  cases c <;> simp [Parameters.height,Parameters.baseB,Parameters.outgoing,face,
    Parameters.phase]
  ring

theorem speed_error : Accurate B.base R a (fun m => p.speed (m,a m))
    (fun m x => face c (p.r m x)) := by
  apply ((t.tilt_error (q.phase hT)).left q.r t.late).point
  intro m x
  cases c <;> simp [face,Parameters.speed]

theorem twist_error (i : Bool) : Accurate B.base R a (fun m => p.twist i (m,a m))
    (fun m => p.baseD i c (m,a m)) := by
  have hi := Datum.const (R := R) (s := B.base) (c := Leg.flag i) (by cases i <;> simp [Leg.flag])
  apply (((q.height_error hT t).left hi t.late).divide (c := 2) (by simp) t.late).point
  intro m x
  cases c <;> simp [Parameters.twist,Parameters.baseB,Parameters.baseD,
    Parameters.after,Parameters.outgoing,Parameters.phase] <;> ring

theorem displacement_error : Accurate B.base R a (fun m => p.displacement (m,a m))
    (p.jump c) := by
  apply ((q.speed_error hT t).left q.width t.late).point
  intro m x
  cases c <;> simp [Parameters.displacement,Parameters.jump,Parameters.width,
    Parameters.coeff,face] <;> ring

theorem asymptote [FiniteDimensional ℂ X] (he : e ∈ R) (i : Bool) :
    Match B.base R a (fields (p.profile i e) a) (fields (p.edge i c e) a) := by
  intro j
  cases j with
  | f => exact q.height_error hT t
  | w => exact q.speed_error hT t
  | d => exact q.twist_error hT t i
  | l | m => exact .of_eq (.of_forall fun _ => rfl)
  | s => exact (q.height_error hT t).spatial he t.late ((q.height hT).at_time t.mem)
  | p =>
    apply ((q.displacement_error hT t).spatial he t.late
      ((q.displacement hT).at_time t.mem)).point
    intro m x
    simp [fields,Parameters.profile,Parameters.edge]

end Good

end
end Tidal.Soliton
