import Tidal.Leg.Time
import Tidal.Leg.Change

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}
variable {v h : α × ℝ → X → State} {k : α × ℝ → X → ℂ} {σ : α → ℂ}
variable {η : α → X → State} {b : α → ℝ}

theorem weightedX {f d : α × ℝ → X → ℂ} (w : α → ℂ) (hf : Space B e f d) :
    Space B e (fun z x => w z.1 * f z x) (fun z x => w z.1 * d z x) :=
  ((Space.constant (fun z => w z.1)).mul hf).point fun _ _ => by rw [zero_mul,zero_add]

namespace Correction
variable (q : Correction B R e i σ (idealDerivative e y) y (jet e y) u)
include q

theorem phaseX : Space B e (fun z x => phase z.2 (u z x))
    (fun z x => phase z.2 (jet e u z x)) := by
  apply (((Space.constant (fun z => (z.2:ℂ))).mul
    ((q.mild .w).1.space e)).add ((q.mild .f).1.space e)).point
  intro z x
  rw [zero_mul,zero_add]
  rfl

theorem heightX_space : Space B e (fun z x => height z.2 (y z x) (u z x))
    (fun z x => heightX z.2 (y z x) (jet e y z x) (u z x) (jet e u z x)) :=
  (((q.frame.state .w).1.space e).mul q.phaseX).sub ((q.mild .w).1.space e)

theorem speedX_space : Space B e (fun z x => speed z.2 (y z x) (u z x))
    (fun z x => speedX z.2 (idealDerivative e y z x)
      (y z x) (jet e y z x) (u z x) (jet e u z x)) :=
  ((q.frame.acc.1.space e).mul q.phaseX).add
    (((q.frame.state .w).1.space e).mul ((q.mild .w).1.space e))

theorem space (j : Slot) : Space B e (fun z x => rebuild σ y u z x j)
    (fun z x => rebuildX e σ (idealDerivative e y) y (jet e y) u z x j) := by
  have hx (a : Slot) : Space B e (fun z x => y z x a) (fun z x => jet e y z x a) :=
    (q.frame.state a).1.space e
  have hu (a : Slot) : Space B e (fun z x => u z x a) (fun z x => jet e u z x a) :=
    (q.mild a).1.space e
  cases j with
  | f => exact (hx .f).add (weightedX (fun a => σ a^2) q.heightX_space)
  | w => exact (hx .w).add (weightedX (fun a => σ a^2) q.speedX_space)
  | m => exact (hx .m).add (weightedX (fun a => σ a^3) (hu .m))
  | l => exact (hx .l).add (weightedX (fun a => σ a^3) (hu .l))
  | d => exact (hx .d).add (weightedX σ (hu .d))
  | s => exact (hx .s).add (weightedX σ (hu .s))
  | p => exact (hx .p).add (weightedX σ (hu .p))

theorem reg (j : Slot) : Regular B R (fun z x => rebuild σ y u z x j) :=
  (q.frame.actual q.mild j).1

theorem derivatives : ∀ᶠ z in (B.space X).l, jet e (rebuild σ y u) z.1 z.2 =
    rebuildX e σ (idealDerivative e y) y (jet e y) u z.1 z.2 :=
  (eventually_all.mpr fun j => (q.space j).value (q.reg j)).mono fun _ hj => funext hj

theorem equation (r : Orbit B i y (jet e y))
    (hen : ∀ᶠ z in (B.space X).l, energy (y z.1 z.2) ≠ 0) (j : Slot) :
    Time B (fun z x => rebuild σ y u z x j)
      (fun z x => rhs i z.2 (rebuild σ y u z x) (jet e (rebuild σ y u) z x) j) := by
  apply (q.rebuildT r hen j).eq
  filter_upwards [q.derivatives] with z hz
  rw [hz]

theorem flow [FiniteDimensional ℂ X] (r : Orbit B i y (jet e y))
    (hen : ∀ᶠ z in (B.space X).l, energy (y z.1 z.2) ≠ 0)
    (he : e ∈ R) (hb : ∀ᶠ a in B.base.l, b a ∈ B.times a)
    (hs : ∀ᶠ z in (B.base.space X).l,
      jet e (rebuild σ y u) (z.1,b z.1) z.2 .f = rebuild σ y u (z.1,b z.1) z.2 .s) :
    Flow B R e i (rebuild σ y u) := by
  have ht := q.equation r hen
  refine ⟨q.reg,ht,?_⟩
  have hf : Time B (fun z x => rebuild σ y u z x .f) (fun z x => rebuild σ y u z x .w) :=
    ht .f
  have hz : Time B (fun z x => jet e (rebuild σ y u) z x .f - rebuild σ y u z x .s)
      (fun _ _ => 0) :=
    ((hf.spatial (q.reg .f) (q.reg .w) he).sub (ht .s)).point fun _ _ => sub_self _
  exact (Time.final hz hb (hs.mono fun _ h => sub_eq_zero.mpr h)).mono
    fun _ h => sub_eq_zero.mp h

end Correction

end
end Tidal.Leg
