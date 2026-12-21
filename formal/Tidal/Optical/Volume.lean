import Tidal.Optical.Bundle
import Tidal.Optical.Area

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

def now (o : Orbit) (c t : ℝ) (m : Plane) (x : ℝ) := A₁ o c t x*m 0+A₂ o t*m 1

theorem shape (h0 : o.a = 0) (ht : 0 ≤ t) (c : ℝ) :
    Bundle (fun z => phase o c z t) (fun m p => path o (label (polar o c) m) p t) (now o c t) := by
  refine ⟨finite_continuous h0 ht c,by unfold now Function.uncurry A₁; fun_prop,?_⟩
  intro z
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · ext i
    fin_cases i
    · rfl
    let p := ray o c z.1 t
    change p 1 + A₁ o c t (p 0)*z.1.1 0 + A₂ o t*z.1.1 1 =
      p 1+(A₁ o c t (p 0)*z.1.1 0 + A₂ o t*z.1.1 1)
    exact add_assoc ..
  ext i
  fin_cases i <;> simp [phase,position]

theorem homeomorphism (h0 : o.a = 0) (ht : 0 ≤ t) (c : ℝ) :
    ∃ e : Space ≃ₜ Space, (e : Space → Space) = (fun z => phase o c z t) ∧
      MeasurePreserving e volume volume := by
  have b := shape h0 ht c
  have he (m) := bijective (label (polar o c) m) (State.chart o 0) ht
  have hc (m) := Liouville.continuous (label (polar o c) m) (State.chart o 0) ht
  obtain ⟨e,he'⟩ := b.homeo fun m =>
    ⟨(Equiv.ofBijective _ (he m)).toHomeomorphOfContinuousClosed
      (hc m) ((finite_drift _ _ ht).proper (hc m)).isClosedMap,rfl⟩
  refine ⟨e,he',?_⟩
  rw [he']
  apply b.volume_preserving
  intro m
  refine ⟨(hc m).measurable,Measure.ext fun S hS => ?_⟩
  change (Measure.map (sheet (label (polar o c) m) (State.chart o 0) t) volume) S = volume S
  rw [Measure.map_apply (hc m).measurable hS]
  have hl := preserves (label (polar o c) m) (State.chart o 0) ht ((hc m).measurable hS)
  rw [image_preimage_eq _ (he m).2] at hl
  exact hl.symm

theorem maps (h0 : o.a = 0) (c : ℝ) :
    ∃ E : ℝ → Space ≃ₜ Space, ∀ t ≥ 0, (E t : Space → Space) = (fun z => phase o c z t) ∧
      MeasurePreserving (E t) volume volume ∧
      ∀ z, Exact form (E t) (fun y => time o c y t) z ∧
        ContDiffAt ℝ ∞ (E t).symm (E t z) := by
  choose e he using fun t => homeomorphism h0 (le_max_left 0 t) c
  refine ⟨e,fun t ht => ?_⟩
  obtain ⟨ha,hb⟩ := he t
  rw [max_eq_right ht] at ha
  refine ⟨ha,hb,fun z => ?_⟩
  have hh : Exact form (e t) (fun y => time o c y t) z := by rw [ha]; exact finite h0 ht c z
  exact ⟨hh,hh.inverse full⟩

namespace Travel
variable (h : Travel o l)
include h

theorem shape (g : FinalGauge o c) :
    Bundle (land g) (fun m => endpoint o (label (polar o c) m)) (correction g) := by
  refine ⟨h.continuous g,by unfold correction Function.uncurry FinalGauge.first; fun_prop,?_⟩
  intro z
  refine Prod.ext rfl ?_
  change z.2+shift o c z.1 = z.2+(0+shift o c z.1)
  rw [zero_add]

theorem volume_preserving (g : FinalGauge o c) : MeasurePreserving (land g) volume volume :=
  (h.shape g).volume_preserving (fun _ => h.area _)

theorem onto (g : FinalGauge o c) : Function.Surjective (land g) :=
  (h.shape g).onto fun _ => (h.uniform _).onto

theorem momentum_volume (g : FinalGauge o c) :
    Continuous (transfer o (polar o c)) ∧
    MeasurePreserving (transfer o (polar o c)) volume volume := by
  have hc := (h.shape g).joint
  exact ⟨hc,(MeasurePreserving.id (volume : Measure Plane)).skew_product
    (g := fun m => endpoint o (label (polar o c) m)) hc.snd.measurable
    (.of_forall fun _ => (h.area _).map_eq)⟩

end Travel

end
end Tidal.Optical
