import Tidal.Still.Curve
import Tidal.Transport.Typical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
def plane (s : Model) (r : Reference) : Plane ≃ₜ Plane where
  toFun := inject s r 0
  invFun := extract s r 0
  left_inv := extract_inject s r 0
  right_inv := inject_extract s r 0
  continuous_toFun := continuous_inject s r 0
  continuous_invFun := continuous_extract s r 0

def meridian (r : Reference) : ℝ ≃ₜ ℝ where
  toFun := r.angle
  invFun := r.label
  left_inv := r.label_angle
  right_inv := r.angle_label
  continuous_toFun := r.continuous
  continuous_invFun := by unfold Reference.label;fun_prop

theorem image (s : Model) (r : Reference) (x : ℝ) :
    plane s r (Still.target x) = Still.target (r.angle x) := by
  change inject s r 0 _ = _
  ext i
  fin_cases i <;> simp [Still.target,inject,shift]

theorem charges (r : Reference) : (mark r 0).m = 0 ∧ (mark r 0).k = 0 :=
  ⟨rfl,mul_zero _⟩

theorem conjugate (h : Radial s r) (hT : s.A ≤ T) (q : Plane) :
    plane s r (evolve s 0 T q) = Particle.path r.o (mark r 0) (plane s r q) (r.time T) := by
  obtain ⟨ha,hb⟩ := h.normalized (h.nonneg T) 0 q
  rw [h.earlier hT] at ha hb
  change inject s r 0 _ = path s r 0 q _
  ext i
  fin_cases i
  · exact ha.symm
  simp [inject,evolve,shift,momentum,Marked.pairing,kinetic,hb]

def curve (s : Model) (r : Reference) (x : ℝ) :=
  (plane s r).symm (Still.launch r.o (mark r 0) (r.angle x))

def pull (s : Model) (r : Reference) (T x : ℝ) :=
  (plane s r).symm (Still.reverse r.o (mark r 0) (r.time T) (r.angle x))

theorem embedding (h : Radial s r) : IsClosedEmbedding (curve s r) :=
  (plane s r).symm.isClosedEmbedding.comp
    ((Still.embedding h.zero (charges r).1 (charges r).2).comp (meridian r).isClosedEmbedding)

end
end Tidal.AtRest
