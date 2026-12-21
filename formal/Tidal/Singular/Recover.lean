import Tidal.Singular.Slope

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

theorem polX : Space q.data.band e (fun z x => (p.free e γ z x).pol (u z x))
    (fun z x => (p.free e γ z x).pol (u z x) * (-2*(p.free e γ z x).slope (u z x))) := by
  have h := Space.constant (X := X) (B := q.data.band) (e := e)
    (fun z => 2*(γ:ℂ)*z.2)
  have hT := Space.constant (B := q.data.band) (e := e) (fun z => (z.2:ℂ))
  apply (h.sub ((hT.add q.heightX).left 2)).exp.point
  intro z x
  simp only [Free.pol,EndData.free,zero_add,zero_sub,neg_mul]

theorem slopeX : Space q.data.band e (p.sLine e) (p.sLineX e) := by
  apply ((datum_space (B := q.data.band) (q.data.f.spatial q.axis) e).add
    ((datum_space (B := q.data.band) (q.data.g.spatial q.axis) e).mul (Space.constant p.elapsed))).point
  intro z x
  simp [EndData.sLineX]

theorem space (i : Slot) :
    Space q.data.band e (fun z x => recover p e γ u z x i)
      (fun z x => (p.free e γ z x).actualX (u z x) (jet e u z x)
        (Jets.D e (p.g z.1) x) (Jets.D e (p.dLine z) x) i) := by
  cases i with
  | w => exact (datum_space (B := q.data.band) q.data.g e).add q.quadraticX
  | f => exact q.heightX
  | d => exact (q.data.dLine.1.space e).add (q.linearX .d)
  | l => exact (datum_space (B := q.data.band) q.data.l e).add (q.linearX .l)
  | m => exact (datum_space (B := q.data.band) q.data.m e).add (q.linearX .m)
  | s => exact q.slopeX.add (q.linearX .s)
  | p =>
    apply ((q.rhoX.mul q.polX).mul (q.correctionX .p)).point
    intro z x
    rw [zero_mul,zero_add]
    rfl

theorem derivatives :
    ∀ᶠ z in (q.data.band.space X).l, jet e (recover p e γ u) z.1 z.2 =
      (p.free e γ z.1 z.2).actualX (u z.1 z.2) (jet e u z.1 z.2)
        (Jets.D e (p.g z.1.1) z.2) (Jets.D e (p.dLine z.1) z.2) := by
  have hh := eventually_all.mpr fun i => (q.space i).value (q.mild i).1
  exact hh.mono fun _ hi => funext hi

theorem flow : LocalWave.Flow q.data.band R e (recover p e γ u) := by
  refine ⟨fun i => (q.mild i).1,?_,q.heightX.value (q.mild .f).1⟩
  intro i
  apply (q.time i).eq
  filter_upwards [q.derivatives] with z hz
  unfold LocalWave.velocity
  rw [hz]
  exact congrFun ((p.free e γ z.1 z.2).physical (u z.1 z.2) (jet e u z.1 z.2)
    (Jets.D e (p.g z.1.1) z.2) (Jets.D e (p.dLine z.1) z.2)) i

end Weighted

end
end Tidal.Singular
