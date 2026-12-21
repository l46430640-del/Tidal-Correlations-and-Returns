import Tidal.Transport.Smooth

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

def stretch (s : Model) (r : Reference) : Plane →ₗ[ℝ] Plane where
  toFun q := ![exp r.κ*q 0,scale s r*q 1]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

theorem det (s : Model) (r : Reference) : LinearMap.det (stretch s r) = factor s r := by
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply,stretch,factor,mul_comm]

theorem continuous_inject (s : Model) (r : Reference) (μ : Plane) : Continuous (inject s r μ) :=
  ((smooth_encode s r).continuous.comp
    ((continuous_const (y := μ) |>.prodMk (continuous_id (X := Plane))).prodMk (continuous_const (y := (0:Plane))))).fst.snd

theorem continuous_extract (s : Model) (r : Reference) (μ : Plane) : Continuous (extract s r μ) := by
  have hh := ((smooth_decode s r).continuous.comp
    (((continuous_const (y := push r μ)).prodMk (continuous_id (X := Plane))).prodMk
      (continuous_const (y := (0:Plane))))).fst.snd
  simpa only [Function.comp_def,decode,pull_push,id_eq] using! hh

theorem kick (u : ℝ → ℝ) (hu : Continuous u) :
    MeasurePreserving (fun p : Plane => (![p 0,p 1+u (p 0)] : Plane)) volume volume := by
  have ht := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y => y+u x) (continuous_snd.add (hu.comp continuous_fst)).measurable
    (.of_forall fun x => (measurePreserving_add_right volume (u x)).map_eq)
  have he := volume_preserving_finTwoArrow ℝ
  exact (he.symm _).comp (ht.comp he)

theorem area_scale (s : Model) (r : Reference) (μ : Plane) :
    Measure.map (inject s r μ) volume = ENNReal.ofReal (factor s r)⁻¹ • volume := by
  let u := fun x => -shift s μ x
  let k := fun p : Plane => (![p 0,p 1+u (p 0)] : Plane)
  have hu : Continuous u := ((smooth_shift s).continuous.comp
    (continuous_const.prodMk continuous_id)).neg
  have hk : MeasurePreserving k volume volume := kick u hu
  let a : Plane := ![r.θ,0]
  have he : inject s r μ = (fun p => a+p) ∘ (stretch s r) ∘ k := by
    ext p i
    fin_cases i <;> simp [a,k,u,stretch,inject,Reference.angle,sub_eq_add_neg]
  have hd := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane)
    (f := stretch s r) (by rw [det]; exact (factor_pos s r).ne')
  have hm := (stretch s r).continuous_of_finiteDimensional.measurable
  rw [he,← Measure.map_map (show Measurable (fun p : Plane => a+p) from measurable_const.add measurable_id) (hm.comp hk.measurable),
    ← Measure.map_map hm hk.measurable,hk.map_eq,hd,det,abs_of_pos (inv_pos.mpr (factor_pos s r)),
    Measure.map_smul,(measurePreserving_add_left volume a).map_eq]

theorem conjugate_area {F : Plane → Plane} (hF : MeasurePreserving F volume volume)
    (s : Model) (r : Reference) (μ : Plane) :
    MeasurePreserving (extract s r μ ∘ F ∘ inject s r μ) volume volume := by
  have hi := (continuous_inject s r μ).measurable
  have ho := (continuous_extract s r μ).measurable
  refine ⟨ho.comp (hF.measurable.comp hi),?_⟩
  rw [← Measure.map_map ho (hF.measurable.comp hi),← Measure.map_map hF.measurable hi,
    area_scale,Measure.map_smul,hF.map_eq,← area_scale s r μ,Measure.map_map ho hi]
  rw [show extract s r μ ∘ inject s r μ = id from funext (extract_inject s r μ),Measure.map_id]

end
end Tidal.Transport
