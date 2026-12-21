import Tidal.Transport.Ends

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

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

namespace Radial
variable (h : Radial s r)
include h

theorem light (ht : 0 ≤ t) :
    horizon r.o t = exp r.κ * ∫ T in s.A..r.clock t, Reduced.rays s.g T := by
  have he : ∀ a ≥ 0, ∃ b, HasDerivAt (horizon r.o) b a ∧
      HasDerivAt (fun y => exp r.κ * ∫ T in s.A..r.clock y, Reduced.rays s.g T) b a := by
    intro a ha
    have hc := Reduced.rays_cont s.solution
    refine ⟨_,dhorizon h.zero ha,?_⟩
    have hh := intervalIntegral.integral_hasDerivAt_right (a := s.A) (b := r.clock a)
      (hc.intervalIntegrable ..) (hc.stronglyMeasurableAtFilter ..) hc.continuousAt
    apply ((hh.comp a (Reference.clock_diff (h.zero.le.trans ha))).const_mul _).congr_deriv
    have hu := h.copy ha 0
    change exp r.κ*(AreaWave.a s.g.v (r.site a 0)*_) = _
    rw [hu.speed,div_mul_cancel₀ _ (r.o.npos hu.1).ne',← hu.area,Model.R,Reference.site,mul_comm]
  simpa only [h.start,intervalIntegral.integral_same,mul_zero,horizon,primitive,sub_zero] using
    FreeFall.together he ht

theorem travel_iff :
    Travel r.o (exp r.κ*l) ↔
    Tendsto (fun T => ∫ u in s.A..T, Reduced.rays s.g u) atTop (𝓝 l) := by
  constructor
  · intro hw
    apply h.tend
    have he := hw.limit.div_const (exp r.κ)
    rw [mul_div_cancel_left₀ _ (exp_pos _).ne'] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [h.light ht,mul_div_cancel_left₀ _ (exp_pos _).ne']
  intro hw
  refine ⟨h.zero,((hw.comp r.late).const_mul _).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (h.light ht).symm

theorem travel (hi : IntegrableOn (Reduced.rays s.g) (Ioi s.A)) :
    Travel r.o (exp r.κ*∫ T in Ioi s.A, Reduced.rays s.g T) :=
  h.travel_iff.mpr (intervalIntegral_tendsto_integral_Ioi s.A hi tendsto_id)

end Radial

end
end Tidal.Transport
