import Tidal.Transport.Flow
import Tidal.Transport.Axial
import Tidal.Optical.Arrive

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

/-- Raw limits in marked coordinates do not involve a reference choice. -/
def finish (s : Model) (z : Space) := limUnder atTop (fun T => flow s T z)
def duration (s : Model) (z : Space) := limUnder atTop (age s z)
def endPlane (s : Model) (μ q : Plane) := limUnder atTop (fun T => evolve s μ T q)

def rest (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (z : Space) :=
  z.1.2 1-Marked.pairing z.1.1 (final s r g (z.1.2 0))

theorem mechanical (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (z : Space) :
    Optical.mechanical g (encode s r z) = scale s r*rest s r g z := by
  simp only [Optical.mechanical,encode,launch,inject,push,shift,rest,Marked.pairing,final,
    Matrix.cons_val,scale]
  have := s.positive
  field_simp
  ring

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem ends (g : FinalGauge r.o r.offset) (z : Space) :
    Tendsto (fun T => flow s T z) atTop (𝓝 (finish s z)) ∧
    encode s r (finish s z) = Optical.land g (encode s r z) := by
  have he : Tendsto (fun T => flow s T z) atTop
      (𝓝 (decode s r (Optical.land g (encode s r z)))) := by
    apply h.tend
    apply (((smooth_decode s r).continuous.tendsto _).comp (hw.tends g (encode s r z))).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [Function.comp_apply,← h.conjugate ht,decode_encode]
  rw [finish,he.limUnder_eq,encode_decode]
  exact ⟨he,rfl⟩

theorem times (z : Space) :
    Tendsto (age s z) atTop (𝓝 (duration s z)) ∧
    factor s r*duration s z = Optical.duration r.o r.offset (encode s r z) := by
  have hk := (factor_pos s r).ne'
  have he : Tendsto (age s z) atTop (𝓝 (Optical.duration r.o r.offset (encode s r z)/factor s r)) := by
    apply h.tend
    apply ((hw.stops r.offset (encode s r z)).div_const _).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [← h.clock ht,mul_div_cancel_left₀ _ hk]
  rw [duration,he.limUnder_eq,mul_div_cancel₀ _ hk]
  exact ⟨he,rfl⟩

theorem plane (μ q : Plane) :
    Tendsto (fun T => evolve s μ T q) atTop (𝓝 (endPlane s μ q)) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  have he := (h.ends hw g ((μ,q),0)).1.fst_nhds.snd_nhds
  rw [show endPlane s μ q = _ from he.limUnder_eq]
  exact he

theorem coordinates (z : Space) :
    (finish s z).1 = (z.1.1,endPlane s z.1.1 z.1.2) ∧
    (finish s z).2 = z.2+(finish s (z.1,0)).2 := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  have hv := (h.ends hw g z).1
  refine ⟨tendsto_nhds_unique hv.fst_nhds
    (tendsto_const_nhds.prodMk_nhds (h.plane hw _ _)),?_⟩
  apply tendsto_nhds_unique hv.snd_nhds
  apply (((h.ends hw g (z.1,0)).1.snd_nhds).const_add z.2).congr
  intro T
  ext i
  simp [flow,position]

theorem terminal (g : FinalGauge r.o r.offset) (z : Space) :
    rest s r g (finish s z) = residual s z.1.1 z.1.2 := by
  have he := (hw.arrives (mark r z.1.1) (inject s r z.1.1 z.1.2))
  apply mul_left_cancel₀ (scale_pos s r).ne'
  rw [← mechanical,(h.ends hw g z).2,Optical.momentum_land]
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp he 1) (h.settles z.1.1 z.1.2).2

theorem nonzero (g : FinalGauge r.o r.offset) (z : Space) :
    Optical.mechanical g (Optical.land g (encode s r z)) ≠ 0 ↔ residual s z.1.1 z.1.2 ≠ 0 := by
  rw [← (h.ends hw g z).2,mechanical,h.terminal hw]
  simp [(scale_pos s r).ne']

end Radial

end
end Tidal.Transport
