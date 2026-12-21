import Tidal.Returns.Projection
import Tidal.FreeFall.Launch
import Tidal.Replica.Drift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

/-- The origin of the radial clock is the launch slice. The connection
on that slice is arbitrary. -/
structure Radial (s : Model) (r : Reference) : Prop where
  zero : r.o.a = 0
  start : r.clock 0 = s.A
  period : exp r.κ*s.P = 2*π
  normal : r.F = 0
  agrees : Represents r s.g

theorem radial (h : Returns.Initial s o κ c θ) :
    ∃ w : Orbit, Radial s (Returns.base w κ c θ) := by
  obtain ⟨w,hw,he,hg⟩ := Returns.rebase h.period le_rfl h.through h.time.ge
  rw [hw] at he
  exact ⟨w,hw,he,h.period,rfl,Returns.represents hg⟩

def scale (s : Model) (r : Reference) := s.K*exp r.κ
def factor (s : Model) (r : Reference) := scale s r * exp r.κ

theorem scale_pos (s : Model) (r : Reference) : 0 < scale s r :=
  mul_pos s.positive (exp_pos _)

theorem factor_pos (s : Model) (r : Reference) : 0 < factor s r :=
  mul_pos (scale_pos ..) (exp_pos _)

namespace Radial
variable (h : Radial s r)
include h

theorem copy (ht : 0 ≤ t) (x : ℝ) : Copy s r t x :=
  Returns.copy h.agrees (h.zero.le.trans ht) x

theorem after (ht : 0 ≤ t) : s.A ≤ r.clock t :=
  h.start ▸ r.order.monotoneOn h.zero.le (h.zero.le.trans ht) ht

theorem earlier (hT : s.A ≤ T) : r.clock (r.time T) = T :=
  Reference.right (by rwa [h.zero,h.start])

theorem nonneg (T : ℝ) : 0 ≤ r.time T := h.zero ▸ r.time_mem T

theorem tend {E : Type*} [TopologicalSpace E] {p : ℝ → E} {a : E}
    (hp : Tendsto (fun t => p (r.clock t)) atTop (𝓝 a)) : Tendsto p atTop (𝓝 a) :=
  (hp.comp r.time_late).congr' ((eventually_ge_atTop s.A).mono fun _ ht =>
    congrArg p (h.earlier ht))

theorem units : r.units s = factor s r := by
  rw [Reference.units,h.normal,zero_div,exp_zero,mul_one,factor,scale,sq,mul_assoc]

theorem first : r.first s*exp r.κ = 1/scale s r := by
  rw [Reference.first,h.normal,zero_div,exp_zero,one_mul,h.units,factor]
  have := scale_pos s r
  field_simp

theorem width (ht : 0 ≤ t) (x : ℝ) :
    base r.o t (r.angle x) = scale s r*s.Bx (r.site t x) := by
  have he := (h.copy ht x).width
  rw [h.units,factor] at he
  apply mul_left_cancel₀ (exp_pos r.κ).ne'
  rw [← he]
  ring

theorem potentials (ht : 0 ≤ t) (x : ℝ) :
    U r.o t (r.angle x) = s.U (r.site t x) ∧
    V r.o t (r.angle x) = exp r.κ*s.V (r.site t x) ∧
    shear r.o r.offset t (r.angle x) = exp r.κ*s.g.q (r.site t x) := by
  have hc := h.copy ht x
  refine ⟨by rw [hc.length,h.normal,zero_div,exp_zero,one_mul],?_,?_⟩
  · rw [hc.other,h.normal,zero_div,exp_zero,mul_one,mul_div_cancel₀ _ (exp_pos _).ne']
  have he := hc.shear
  rw [r.shift,h.normal,exp_zero,one_mul] at he
  apply mul_right_cancel₀ (r.first_pos s).ne'
  rw [← he]
  ring

end Radial

end
end Tidal.Transport
