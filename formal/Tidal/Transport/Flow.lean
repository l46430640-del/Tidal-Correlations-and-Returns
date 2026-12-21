import Tidal.Transport.Encode
import Tidal.Transport.Rates
import Tidal.Optical.Phase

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

def position (s : Model) (z : Space) (T : ℝ) : Plane :=
  fun i => z.2 i+orbit s z.1.1 z.1.2 i T

def flow (s : Model) (T : ℝ) (z : Space) : Space :=
  ((z.1.1,evolve s z.1.1 T z.1.2),position s z T)

def age (s : Model) (z : Space) := elapsed s z.1.1 z.1.2

theorem flow_start (s : Model) (z : Space) : flow s s.A z = z := by
  rw [flow,initial]
  refine Prod.ext rfl ?_
  ext i
  simp [position,orbit,primitive]

theorem age_start (s : Model) (z : Space) : age s z s.A = 0 := by
  simp [age,elapsed,FreeFall.elapsed,primitive]

namespace Radial
variable (h : Radial s r)
include h

theorem clock (ht : 0 ≤ t) (z : Space) :
    factor s r*age s z (r.clock t) = Optical.time r.o r.offset (encode s r z) t := by
  let μ := z.1.1
  let q := z.1.2
  have he : ∀ a ≥ 0, ∃ b, HasDerivAt (fun t => factor s r*age s z (r.clock t)) b a ∧
      HasDerivAt (Optical.time r.o r.offset (encode s r z)) b a := by
    intro a ha
    refine ⟨_,?_,(h.flight μ q).projects.dproper ha⟩
    apply HasDerivAt.congr_deriv _ (h.speed ha μ q).1.symm
    exact (((FreeFall.free s μ q).delapsed (h.after ha)).comp a
      (Reference.clock_diff (h.zero.le.trans ha))).const_mul _
  simpa only [h.start,age_start,mul_zero,sub_zero,Optical.time,Particle.proper,primitive,
    intervalIntegral.integral_same] using FreeFall.together he ht

theorem dlift (ht : 0 ≤ t) (z : Space) (i : Fin 2) :
    ∃ b, HasDerivAt (fun a => (encode s r (flow s (r.clock a) z)).2 i) b t ∧
      HasDerivAt (fun a => (Optical.phase r.o r.offset (encode s r z) a).2 i) b t := by
  let μ := z.1.1
  let q := z.1.2
  have hp := (h.flight μ q).projects
  have hd (i : Fin 2) := (((dorbit (h.after ht) μ q i).const_add (z.2 i)).comp t
    (Reference.clock_diff (h.zero.le.trans ht))).add
    ((antiderivative_diff (s.initial.smooth i) _).comp t
    ((h.motion ht μ q).comp t (Reference.clock_diff (h.zero.le.trans ht))))
  fin_cases i
  · refine ⟨_,(hd 0).const_mul (factor s r),?_⟩
    exact ((primitive_deriv (fun _ hs => (hp.cyclic hs r.offset).continuousWithinAt) ht).const_add
      ((encode s r z).2 0)).congr_deriv (h.rates ht μ q).1
  refine ⟨_,(hd 1).const_mul (scale s r),?_⟩
  exact ((primitive_deriv (fun _ hs => (hp.planar hs).continuousWithinAt) ht).const_add
    ((encode s r z).2 1)).congr_deriv (h.rates ht μ q).2

/-- The geodesic phase map is conjugate to the optical phase map for
every finite time, including the two cyclic translations. -/
theorem conjugate (ht : 0 ≤ t) (z : Space) :
    encode s r (flow s (r.clock t) z) = Optical.phase r.o r.offset (encode s r z) t := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · ext i
    fin_cases i
    · exact (h.normalized ht _ _).1.symm
    exact (h.canonical ht _ _).symm
  ext i
  have he := FreeFall.together (fun a ha => h.dlift ha z i) ht
  rw [h.start,flow_start,Optical.launched h.zero] at he
  exact sub_left_inj.mp he

theorem formula (hT : s.A ≤ T) (z : Space) :
    flow s T z = decode s r (Optical.phase r.o r.offset (encode s r z) (r.time T)) := by
  rw [← h.conjugate (h.nonneg T),h.earlier hT,decode_encode]

end Radial

end
end Tidal.Transport
