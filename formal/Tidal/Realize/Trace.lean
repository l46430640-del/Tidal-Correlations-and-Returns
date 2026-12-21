import Tidal.Realize.Inputs
import Tidal.Track.Global
import Tidal.Strip.Exponent
import Tidal.Bounds.Final

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}
variable {d : α → Vector m}
variable {u : α × ℝ → Domain m → State} {Q : α × ℝ → Domain m → ℂ}

def observe : Option Field → State → ℂ
  | none => fun y => y .d
  | some .w => fun y => y .w
  | some .f => fun y => y .f
  | some .n => fun y => Complex.exp (y .l)
  | some .M => fun y => y .m
  | some .F => fun y => y .p

def name (j : Index m) : Option Field := j.map Prod.fst

def reading (A : α → ℝ) (u : α × ℝ → Domain m → State)
    (j : Option Field) (i : α) (x : Domain m) := observe j (u (i,A i) x)

def value (d : α → Vector m) (A : α → ℝ) : Option Field → α → Domain m → ℂ
  | none => fun i x => varied (embed (d i)) none x + Track.shift (family d) A m i x
  | some .w => fun i => poly (d i) .w
  | some .f => fun i => poly (d i) .f
  | some .n => fun i => poly (d i) .n
  | some .M => fun i => completed (d i) 0
  | some .F => fun i => completed (d i) 1

namespace Input
variable (h : Input s A d δ G)
include h

theorem datum (j : Option Field) : Datum s (realSlice m) (value d A j) := by
  match j with
  | none => exact h.start.twist.add h.start.shift_data
  | some .w => exact h.analytic .w
  | some .f => exact h.analytic .f
  | some .n => exact h.analytic .n
  | some .M => exact h.start.slopes 0 (Nat.zero_le _)
  | some .F => exact h.start.slopes 1 h.positive

theorem correct_reading
    (hm : LocalWave.Match s (realSlice m) A (LocalWave.fields u A) (Track.target (family d) A m))
    (j : Option Field) : Accurate s (realSlice m) A (reading A u j) (value d A j) := by
  match j with
  | none => exact hm .d
  | some .w => exact hm .w
  | some .f => exact hm .f
  | some .M => exact hm .m
  | some .F => exact hm .p
  | some .n =>
    exact (hm .l).exponential h.late (h.analytic .n)
      (((h.analytic .n).tame.apart h.na).ne.mono fun _ hz => Complex.exp_log hz)

theorem jet (j : Index m) :
    ∀ᶠ z in (s.space (Params m)).l,
      (D (axis (Params m)))^[order j] (value d A (name j) z.1) (0,z.2) =
        embed (d z.1) j + z.2 j := by
  rcases j with _ | ⟨c,k⟩
  · exact .of_forall fun z => by
      simp only [order,Function.iterate_zero_apply,name,Option.map_none,value,Track.shift_center,
        add_zero,varied]
  · filter_upwards [h.jets c,h.chain.completed] with z hz hu
    have hc := hz k k.isLt
    rw [show pick m c k.val = some (c,k) by simp [pick,k.isLt]] at hc
    cases c with
    | M => exact (hu.initial k k.isLt).trans hc
    | F => exact (hu.other h.positive k k.isLt).trans hc
    | _ => exact hc

end Input

end
end Tidal.Realize
