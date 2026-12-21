import Tidal.Singular.Weighted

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

theorem lineT {a b : α → X → ℂ} :
    Time q.data.band (fun z x => a z.1 x + b z.1 x * p.elapsed z)
      (fun z x => b z.1 x) := by
  have ht : Time (X := X) q.data.band (fun z _ => p.elapsed z) (fun _ _ => 1) :=
    (Time.clock.sub (Time.static (fun i _ => (p.start i:ℂ)))).point fun _ _ => sub_zero _
  exact ((Time.static a).add ((Time.static b).mul ht)).point fun _ _ => by ring

theorem heightT : Time q.data.band (fun z x => (p.free e γ z x).height (u z x))
    (fun z x => (p.free e γ z x).speed (u z x)) := by
  apply ((q.lineT (a := p.f) (b := p.g)).add (q.rhoT.mul (q.rate .f))).point
  intro z x
  simp only [Free.du,Free.diag,Free.rhs,Free.speed,Free.ρ,EndData.free]
  ring

theorem polT : Time q.data.band (fun z x => (p.free e γ z x).pol (u z x))
    (fun z x => (p.free e γ z x).pol (u z x) *
      (2*γ - 2*(1+(p.free e γ z x).speed (u z x)))) := by
  have h := (Time.clock (X := X) (B := q.data.band)).left (2*(γ:ℂ))
  apply (h.sub ((Time.clock.add q.heightT).left 2)).exp.point
  intro z x
  simp only [Free.pol,EndData.free,mul_one]

theorem time (i : Slot) :
    Time q.data.band (fun z x => recover p e γ u z x i)
      (fun z x => (p.free e γ z x).actualT (u z x) (jet e u z x)
        (Jets.D e (p.g z.1) x) i) := by
  cases i with
  | w =>
    apply ((Time.static p.g).add ((q.rhoT.pow 2).mul (q.rate .w))).point
    intro z x
    simp [Free.actualT,Free.ρ,EndData.free]
  | f => exact (q.lineT (a := p.f) (b := p.g)).add (q.rhoT.mul (q.rate .f))
  | d => exact (q.lineT (a := p.d) (b := p.drift)).add (q.rhoT.mul (q.rate .d))
  | l => exact ((Time.static p.l).add
      (q.rhoT.mul (q.rate .l))).point fun _ _ => zero_add _
  | m => exact ((Time.static p.m).add
      (q.rhoT.mul (q.rate .m))).point fun _ _ => zero_add _
  | s =>
    exact (q.lineT (a := fun i => Jets.D e (p.f i)) (b := fun i => Jets.D e (p.g i))).add
      (q.rhoT.mul (q.rate .s))
  | p => exact (q.rhoT.mul q.polT).mul (q.rate .p)

end Weighted

end
end Tidal.Singular
