import Tidal.Transport.Area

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

theorem triangular {M : Space → Space} {j : Plane → Plane → Plane} (hc : Continuous M)
    (he : ∀ z, (M z).1 = (z.1.1,j z.1.1 z.1.2) ∧ (M z).2 = z.2+(M (z.1,0)).2) :
    Optical.Bundle M j (fun _ _ => 0) := by
  refine ⟨hc,continuous_const,?_⟩
  intro z
  refine Prod.ext ?_ (he z).2
  rw [(he z).1]
  refine Prod.ext rfl ?_
  ext i
  fin_cases i
  · rfl
  exact (add_zero _).symm

theorem sector {M : Space → Space} {j : Plane → Plane → Plane} {g : Plane → ℝ → ℝ}
    (hb : Optical.Bundle M j g) (hv : ∀ m, MeasurePreserving (j m) volume volume)
    (μ : Plane) : MeasurePreserving (fun q => (M ((μ,q),0)).1.2) volume volume := by
  have hc : Continuous (g μ) := hb.gauge.comp (continuous_const.prodMk continuous_id)
  have he : (fun q => (M ((μ,q),0)).1.2) = Scattering.kick g μ ∘ j μ := by
    ext q : 1
    rw [hb.shape]
    rfl
  rw [he]
  exact (kick (g μ) hc).comp (hv μ)

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h

theorem bundle (hT : s.A ≤ T) :
    Optical.Bundle (flow s T) (fun μ => evolve s μ T) (fun _ _ => 0) := by
  refine triangular (continuous_iff_continuousAt.mpr fun z => (h.finite hT z).smooth.continuousAt) ?_
  intro z
  refine ⟨rfl,?_⟩
  ext i; simp [flow,position]

theorem area (hT : s.A ≤ T) (μ : Plane) :
    MeasurePreserving (evolve s μ T) volume volume := by
  have ht := h.nonneg T
  have hb := Optical.shape h.zero ht r.offset
  have hj := sector hb (by
    intro m
    let a := label (polar r.o r.offset) m
    have hc := Liouville.continuous a (State.chart r.o 0) ht
    refine ⟨hc.measurable,Measure.ext fun S hS => ?_⟩
    change (Measure.map (Particle.sheet a (State.chart r.o 0) (r.time T)) volume) S = volume S
    rw [Measure.map_apply hc.measurable hS]
    have hl := preserves a (State.chart r.o 0) ht (hc.measurable hS)
    rw [image_preimage_eq _ (bijective a (State.chart r.o 0) ht).2] at hl
    exact hl.symm) (push r μ)
  have hi := conjugate_area hj s r μ
  convert! hi using 1
  ext q : 1
  have he := h.formula hT ((μ,q),0)
  have hp := congrArg (fun z : Space => z.1.2) he
  change evolve s μ T q = _ at hp
  rw [hp]
  simp only [Function.comp_apply,decode,encode,launch,Optical.phase,pull_push]

theorem volume (hT : s.A ≤ T) :
    MeasurePreserving (flow s T) MeasureTheory.volume MeasureTheory.volume :=
  (h.bundle hT).volume_preserving (h.area hT)

include hw

theorem shape : Optical.Bundle (finish s) (endPlane s) (fun _ _ => 0) :=
  triangular (h.continuous hw) (h.coordinates hw)

theorem plane_area (μ : Plane) :
    MeasurePreserving (endPlane s μ) MeasureTheory.volume MeasureTheory.volume := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  have hb := hw.shape g
  have hj := sector hb (fun _ => hw.area _) (push r μ)
  convert! conjugate_area hj s r μ using 1
  ext q : 1
  have he := (h.coordinates hw ((μ,q),0)).1
  rw [h.formula_end hw g] at he
  have hp := congrArg Prod.snd he.symm
  change endPlane s μ q = _ at hp
  rw [hp]
  simp only [Function.comp_apply,decode,encode,launch,Optical.land,adjust,Liouville.transfer,pull_push]

theorem plane_onto (μ : Plane) : Function.Surjective (endPlane s μ) := by
  intro q
  obtain ⟨z,hz⟩ := h.onto hw ((μ,q),0)
  have he := (h.coordinates hw z).1.symm
  rw [hz] at he
  obtain ⟨rfl,hq⟩ := Prod.mk.inj he
  exact ⟨_,hq⟩

theorem preserves : MeasurePreserving (finish s) MeasureTheory.volume MeasureTheory.volume :=
  (h.shape hw).volume_preserving (h.plane_area hw)

end Radial

end
end Tidal.Transport
