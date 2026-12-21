import Tidal.Singular.Time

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

theorem correctionX (i : Slot) : Space q.data.band e (fun z x => u z x i)
    (fun z x => jet e u z x i) := (q.solution.fast i).1.space e

theorem linearX (i : Slot) : Space q.data.band e
    (fun z x => (p.free e γ z x).ρ * u z x i)
    (fun z x => (p.free e γ z x).ρ * jet e u z x i) :=
  (q.rhoX.mul (q.correctionX i)).point fun _ _ => by rw [zero_mul,zero_add]; rfl

theorem quadraticX : Space q.data.band e
    (fun z x => (p.free e γ z x).ρ^2 * u z x .w)
    (fun z x => (p.free e γ z x).ρ^2 * jet e u z x .w) :=
  ((q.rhoX.pow 2).mul (q.correctionX .w)).point fun _ _ => by
    rw [mul_zero,zero_mul,zero_add]; rfl

theorem heightErrorT : Time q.data.band
    (fun z x => (p.free e γ z x).ρ * u z x .f)
    (fun z x => (p.free e γ z x).ρ^2 * u z x .w) := by
  apply (q.rhoT.mul (q.rate .f)).point
  intro z x
  simp only [Free.du,Free.diag,Free.rhs,Free.ρ,EndData.free]
  ring

theorem slopeErrorT : Time q.data.band
    (fun z x => (p.free e γ z x).ρ * u z x .s)
    (fun z x => (p.free e γ z x).ρ^2 * jet e u z x .w) := by
  apply (q.rhoT.mul (q.rate .s)).point
  intro z x
  simp only [Free.du,Free.diag,Free.rhs,Free.ρ,EndData.free]
  ring

variable [FiniteDimensional ℂ X]

/-- The independently solved slope is the derivative of the height.
Only the exponentially small corrections need to be commuted. -/
theorem slope_error :
    ∀ᶠ z in (q.data.band.space X).l,
      Jets.D e (fun x => (p.free e γ z.1 x).ρ * u z.1 x .f) z.2 =
      (p.free e γ z.1 z.2).ρ * u z.1 z.2 .s := by
  have hf := q.prepared.rho.mul (q.correction .f)
  have hw := (q.prepared.rho.mild.pow 2).mul (q.correction .w)
  have hd := q.heightErrorT.spatial hf.1 hw.1 q.axis
  have hz := (hd.sub q.slopeErrorT).eq (dg := fun _ _ => 0)
    ((q.quadraticX.value hw.1).mono fun _ hi => sub_eq_zero.mpr hi)
  have he := Time.vanish hz (.of_forall fun i => Ici_mem_atTop (p.start i))
    ((hf.spatial q.axis).sub q.flux).2
  exact he.mono fun _ hi => sub_eq_zero.mp hi

omit [FiniteDimensional ℂ X] in
theorem lineX : Space q.data.band e p.fLine (p.sLine e) := by
  apply ((datum_space q.data.f e).add
    ((datum_space q.data.g e).mul (Space.constant p.elapsed))).point
  intro z x
  simp [EndData.sLine]

theorem heightX : Space q.data.band e
    (fun z x => (p.free e γ z x).height (u z x))
    (fun z x => (p.free e γ z x).slope (u z x)) := by
  have hf := (q.prepared.rho.mul (q.correction .f)).1
  exact q.lineX.add ((hf.space e).eq q.slope_error)

end Weighted

end
end Tidal.Singular
