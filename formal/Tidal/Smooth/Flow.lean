import Tidal.Smooth.Restriction

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Smooth
noncomputable section
open scoped NNReal

open Disk Jets
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {a : ℝ} {n : ℕ}
  {U : Set X} {f g : ℝ → X → ℂ}
open Singular LocalWave
variable {e : X} {u : ℝ → X → State} {Q : ℝ → X → ℂ}

def slopes (e : X) (u : ℝ → X → State) (t : ℝ) (x : X) : State :=
  fun i => Jets.D e (fun y => u t y i) x

def source (e : X) (u : ℝ → X → State) (t : ℝ) (x : X) :=
  rhs t (u t x) (slopes e u t x)

def polar (u : ℝ → X → State) (t : ℝ) (x : X) :=
  other t (u t x) * invn (u t x) * u t x .m

structure Cylinder (a : ℝ) (U : Set X) (e : X) (u : ℝ → X → State)
    (Q : ℝ → X → ℂ) : Prop where
  domain : IsOpen U
  data : ∀ i, Slice a U (fun t x => u t x i)
  time : ∀ i, Rate a U (fun t x => u t x i) (fun t x => source e u t x i)
  potential : Slice a U Q
  flow : Rate a U Q (polar u)

theorem Level.source [FiniteDimensional ℂ X] (ho : IsOpen U) (e : X)
    (H : ∀ i, Level a U n (fun t x => u t x i)) (i : Slot) :
    Level a U n (fun t x => Smooth.source e u t x i) := by
  have V (j : Slot) : Level a U n (fun t x => slopes e u t x j) := (H j).spatial ho e
  have hr : Level a U n (fun t _ => area t) := ((const (-2)).mul time).exp
  have hi : Level a U n (fun t x => invn (u t x)) := (H .l).neg.exp
  have ht : Level a U n (fun t x => twist (u t x)) := ((const 2).mul (H .d)).exp
  have hy : Level a U n (fun t x => length (u t x)) := ((const 2).mul (H .f)).exp
  have hz : Level a U n (fun t x => other t (u t x)) :=
    ((const (-2)).mul (time.add (H .f))).exp
  have he : Level a U n (fun t x => energy t (u t x)) :=
    (H .w).sq.add (hi.sq.mul (((hr.mul (H .s).sq).add (hz.mul (H .m).sq)).add (hy.mul (H .p).sq)))
  cases i with
  | w =>
    exact (((hr.mul hi.sq).mul ((V .s).sub ((V .l).mul (H .s)))).add
      (hi.sq.mul ((hz.mul (H .m).sq).sub (hy.mul (H .p).sq)))).add ((ht.mul (H .w)).div 2)
  | f => exact H .w
  | d => exact (const 1).add ((ht.sub he).div 4)
  | l => exact ht.neg.div 2
  | m =>
    exact (hy.mul hi).mul ((V .p).add ((((const 2).mul (H .s)).sub (V .l)).mul (H .p)))
  | s => exact V .w
  | p =>
    exact (hz.mul hi).mul ((V .m).sub ((((const 2).mul (H .s)).add (V .l)).mul (H .m)))

namespace Cylinder
variable [FiniteDimensional ℂ X] (h : Cylinder a U e u Q)
include h

theorem analytic (i : Slot) : Series a U (fun t x => u t x i) := by
  intro n
  induction n generalizing i with
  | zero => rw [Level]; exact h.data i
  | succ n ih => exact Level.create (h.data i) (h.time i) (Level.source h.domain e ih i)

theorem primitive : Series a U Q := by
  intro n
  cases n with
  | zero => rw [Level]; exact h.potential
  | succ n =>
    have H (j : Slot) := h.analytic j n
    exact Level.create h.potential h.flow
      ((((Level.const (-2)).mul (Level.time.add (H .f))).exp.mul (H .l).neg.exp).mul (H .m))

end Cylinder

end
end Tidal.Smooth
