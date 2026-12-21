import Tidal.Transport.Ends
import Tidal.Transport.Exact
import Tidal.Optical.Compact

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

def regular (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) :=
  {z | rest s r g z ≠ 0}

theorem regular_iff (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (z : Space) :
    z ∈ regular s r g ↔ encode s r z ∈ Optical.free g := by
  change rest s r g z ≠ 0 ↔ Optical.mechanical g (encode s r z) ≠ 0
  rw [mechanical,mul_ne_zero_iff,and_iff_right (scale_pos s r).ne']

theorem regular_open (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) :
    IsOpen (regular s r g) := by
  rw [show regular s r g = encode s r ⁻¹' Optical.free g from Set.ext (regular_iff s r g)]
  exact (Optical.open_free g).preimage (smooth_encode ..).continuous

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem formula_end (g : FinalGauge r.o r.offset) :
    finish s = decode s r ∘ Optical.land g ∘ encode s r := by
  ext z : 1
  simp only [Function.comp_apply,← (h.ends hw g z).2,decode_encode]

theorem continuous : Continuous (finish s) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  rw [h.formula_end hw g]
  exact (smooth_decode ..).continuous.comp ((hw.continuous g).comp (smooth_encode ..).continuous)

theorem onto : Function.Surjective (finish s) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  rw [h.formula_end hw g]
  exact (chart s r).symm.surjective.comp ((hw.onto g).comp (chart s r).surjective)

theorem action (hz : residual s z.1.1 z.1.2 ≠ 0) :
    Exact Optical.form (finish s) (duration s) z := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  exact descend (hw.through g ((h.nonzero hw g _).mpr hz)).2
    (fun y => (h.ends hw g y).2) (fun y => (h.times hw y).2)

def source (s : Model) (g : FinalGauge r.o r.offset) (hw : Travel r.o l) :=
  decode s r ∘ hw.source g ∘ encode s r

theorem right (g : FinalGauge r.o r.offset) (w : Space) :
    finish s (source s g hw w) = w := by
  rw [h.formula_end hw g]
  simp only [source,Function.comp_apply,encode_decode,hw.right,decode_encode]

theorem left (g : FinalGauge r.o r.offset) (hz : finish s z ∈ regular s r g) :
    source s g hw (finish s z) = z := by
  rw [regular_iff,(h.ends hw g z).2] at hz
  simp only [source,Function.comp_apply,(h.ends hw g z).2,hw.inverse g hz,decode_encode]

omit h hw in
theorem smooth_source (g : FinalGauge r.o r.offset) (hw : Travel r.o l)
    (hz : z ∈ regular s r g) : ContDiffAt ℝ ∞ (source s g hw) z :=
  (smooth_decode s r).contDiffAt.comp z
    ((hw.inverse_smooth g ((regular_iff ..).mp hz)).comp z (smooth_encode s r).contDiffAt)

theorem diffeo (g : FinalGauge r.o r.offset) :
    let Ω := regular s r g
    IsOpen Ω ∧ IsOpen (finish s ⁻¹' Ω) ∧
    BijOn (finish s) (finish s ⁻¹' Ω) Ω ∧
    (∀ z ∈ finish s ⁻¹' Ω, Exact Optical.form (finish s) (duration s) z) ∧
    ∃ f : Space → Space, ContDiffOn ℝ ∞ f Ω ∧ LeftInvOn f (finish s) (finish s ⁻¹' Ω) ∧
      RightInvOn f (finish s) Ω := by
  have hr := regular_open s r g
  have hl : LeftInvOn (source s g hw) (finish s) (finish s ⁻¹' regular s r g) :=
    fun _ hz => h.left hw g hz
  refine ⟨hr,hr.preimage (h.continuous hw),⟨mapsTo_preimage ..,hl.injOn,?_⟩,?_,
    source s g hw,fun _ hz => (smooth_source g hw hz).contDiffWithinAt,hl,
    fun w _ => h.right hw g w⟩
  · intro w hw'
    exact ⟨source s g hw w,show finish s (source s g hw w) ∈ regular s r g by
      rwa [h.right hw g],h.right hw g w⟩
  intro z hz
  exact h.action hw (by rw [← h.terminal hw g z]; exact hz)

end Radial

end
end Tidal.Transport
