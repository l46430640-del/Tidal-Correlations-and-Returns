import Tidal.Soliton.Energy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {s : Scale α} {R : Submodule ℝ X} {e : X} {i : Bool} {a b : α → ℝ}
variable {p : Parameters α X}

namespace Parameters
variable (p : Parameters α X)

omit [NormedSpace ℂ X] in
theorem incomingT : Time B p.incoming (fun z x => -p.r z.1 x) := by
  apply ((Time.static p.H).sub ((Time.static p.r).mul Time.clock)).point
  intro z x
  ring

omit [NormedSpace ℂ X] in
theorem lineT (i : Bool) : Time B (p.line i) (fun z => p.drift i z.1) := by
  apply ((Time.static p.d).add ((Time.static (p.drift i)).mul Time.clock)).point
  intro z x
  ring

omit [NormedSpace ℂ X] in
theorem phaseT : Time B p.phase (fun z => p.r z.1) := by
  apply ((Time.static p.ell).sub p.incomingT).point
  intro z x
  ring

end Parameters

namespace Good
variable (q : Good B.base R p) (hT : Bounds.Bounded B.scale Prod.snd)
include q hT

theorem heightT : Time B p.height p.speed := by
  apply ((Time.static p.ell).add (roof_time (q.phase hT) p.phaseT)).point
  exact fun _ _ => zero_add _

theorem speedT : Time B p.speed (acc p) := by
  apply ((Time.static p.r).mul (tilt_time (q.phase hT) p.phaseT)).eq
  filter_upwards [q.accel hT] with z hz
  rw [hz,Parameters.speed]
  ring

theorem displacementT : Time B p.displacement p.flux := by
  apply ((Time.static p.width).mul ((q.speedT hT).add (Time.static p.r))).eq
  filter_upwards [q.width_acc (B := B)] with z hz
  rw [zero_mul,zero_add,add_zero,hz]

theorem twistT (i : Bool) : Time B (p.twist i) (fun z x =>
    1 - ((p.speed z x - Leg.flag i)^2 + acc p z x) / 4) := by
  apply ((p.lineT i).add ((((q.heightT hT).sub p.incomingT).left (Leg.flag i)).div 2)).eq
  filter_upwards [q.accel hT] with z hz
  rw [hz,Parameters.drift]
  ring

theorem fluxX (e : X) : Space B e p.flux (fun z x =>
    Complex.exp (-2*p.height z x) * Complex.exp (-p.l z.1 x) *
      (Jets.D e (p.j z.1) x - (2*Jets.D e (p.height z) x +
        Jets.D e (p.l z.1) x)*p.j z.1 x)) := by
  have hs := (((q.height hT).reg.space e).left (-2)).exp
  apply ((hs.mul (datum_space q.l e).neg.exp).mul (datum_space q.j e)).point
  intro z x
  ring

theorem orbit [FiniteDimensional ℂ X] (he : e ∈ R) (i : Bool) :
    Leg.Orbit B i (p.profile i e) (jet e (p.profile i e)) := by
  intro j
  cases j with
  | f => exact q.heightT hT
  | w => exact q.speedT hT
  | d => exact q.twistT hT i
  | m => exact Time.static p.j
  | l => exact Time.static p.l
  | s => exact (q.heightT hT).spatial (q.height hT).reg (q.speed hT).reg he
  | p =>
    have hd := (q.displacementT hT).spatial (q.displacement hT).reg (q.flux hT).reg he
    apply ((Time.static p.o).add hd).eq
    filter_upwards [(q.fluxX hT e).value (q.flux hT).reg] with z hz
    rw [zero_add,hz]
    rfl

end Good

end
end Tidal.Soliton
