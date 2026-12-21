import Tidal.Transport.Momentum
import Tidal.Optical.Alignment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

/-- All velocities refer to the unscaled orthonormal frame of the launch. -/
structure Axial (s : Model) (r : Reference) (μ q : Plane) : Prop where
  axis : Tendsto (fun T => (tangentAt s μ q T).b/(tangentAt s μ q T).G) atTop
    (𝓝 (residual s μ q/|residual s μ q|))
  speed : Tendsto (fun T => s.K*((1/(tangentAt s μ q T).G)/√(r.o.φ (r.time T))))
    atTop (𝓝 0)
  first : Tendsto (fun T => s.K*((tangentAt s μ q T).x/(tangentAt s μ q T).G/
    √(r.o.φ (r.time T)))) atTop (𝓝 0)
  second : Tendsto (fun T => s.K*((tangentAt s μ q T).y/(tangentAt s μ q T).G/
    √(r.o.φ (r.time T)))) atTop (𝓝 ((μ 1-r.c*μ 0)/|residual s μ q|))
  gap : Tendsto (fun T => s.K^2*((1-|(tangentAt s μ q T).b/(tangentAt s μ q T).G|)/
    r.o.φ (r.time T))) atTop (𝓝 ((μ 1-r.c*μ 0)^2/(2*residual s μ q^2)))

namespace Radial
variable (h : Radial s r)
include h

theorem energy (μ q : Plane) :
    Tendsto (fun T => s.Bx (T,track s μ q T)*(tangentAt s μ q T).G)
      atTop (𝓝 |residual s μ q|) := by
  have he := (Optical.energy_limit r.o (mark r μ) (h.settles μ q).2).div_const (scale s r)
  have hs := scale_pos s r
  rw [abs_mul,abs_of_pos hs,mul_div_cancel_left₀ _ hs.ne'] at he
  apply h.tend
  apply he.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← h.velocity ht]
  let p := path s r μ q
  change packet r.o (mark r μ) p t/scale s r =
    s.Bx (r.site t (track s μ q (r.clock t)))*
      (packet r.o (mark r μ) p t/base r.o t (p t 0))
  rw [show p t 0 = _ from (h.normalized ht μ q).1,h.width ht]
  have := s.Bpos (r.site t (track s μ q (r.clock t)))
  field_simp

theorem observe {f : Velocity → ℝ → ℝ}
    (hp : Tendsto (fun t => f (u r.o r.offset (launch s r μ q) t) (r.o.φ t)) atTop (𝓝 a)) :
    Tendsto (fun T => f (tangentAt s μ q T) (r.o.φ (r.time T))) atTop (𝓝 a) := by
  apply h.tend
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Reference.left (h.zero.le.trans ht),h.velocity ht]

theorem axial (ha : residual s μ q ≠ 0) : Axial s r μ q := by
  have hs := scale_pos s r
  have hk := s.positive
  have he := Optical.alignment r.o (mark r μ) (h.settles μ q).2 (mul_ne_zero hs.ne' ha)
  have hp := he.axis
  rw [abs_mul,abs_of_pos hs,mul_div_mul_left _ _ hs.ne'] at hp
  have hu := he.speed.const_mul s.K
  have hv := he.first.const_mul s.K
  rw [mul_zero] at hu hv
  have hw := he.second.const_mul s.K
  have hd := he.gap.const_mul (s.K^2)
  rw [Optical.mismatch,mismatch,abs_mul,abs_of_pos hs,scale] at hw
  rw [Optical.mismatch,mismatch,scale] at hd
  refine ⟨h.observe (f := fun v _ => v.b/v.G) hp,
    h.observe (f := fun v d => s.K*(1/v.G/√d)) hu,
    h.observe (f := fun v d => s.K*(v.x/v.G/√d)) hv,?_,?_⟩
  · apply h.observe (f := fun v d => s.K*(v.y/v.G/√d))
    convert! hw using 2
    field_simp
  apply h.observe (f := fun v d => s.K^2*((1-|v.b/v.G|)/d))
  convert! hd using 2
  field_simp

end Radial

end
end Tidal.Transport
