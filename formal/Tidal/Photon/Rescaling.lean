import Tidal.Photon.Sheets
import Tidal.Transport.Volume

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

def multiply (a : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun q := ![q 0,a*q 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' b x := by ext i; fin_cases i <;> simp [mul_left_comm]

theorem multiply_det (a : ℝ) : LinearMap.det (multiply a) = a := by
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply,multiply]

theorem multiply_right (ha : a ≠ 0) (q : Plane) : multiply a (multiply a⁻¹ q) = q := by
  ext i; fin_cases i <;> simp [multiply,ha]

theorem conjugate {f : Plane → Plane} (ha : a ≠ 0) (hv : MeasurePreserving f volume volume) :
    MeasurePreserving (multiply a ∘ f ∘ multiply a⁻¹) volume volume := by
  have hi := (multiply a⁻¹).continuous_of_finiteDimensional.measurable
  have ho := (multiply a).continuous_of_finiteDimensional.measurable
  have hh := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane)
    (f := multiply a⁻¹) (by rw [multiply_det]; exact inv_ne_zero ha)
  refine ⟨ho.comp (hv.measurable.comp hi),?_⟩
  rw [← Measure.map_map ho (hv.measurable.comp hi),← Measure.map_map hv.measurable hi,
    hh,Measure.map_smul,hv.map_eq,← hh,Measure.map_map ho hi,
    show multiply a ∘ multiply a⁻¹ = id from funext (multiply_right ha),Measure.map_id]

variable (h : Travel o l)

theorem sheet_preserves {F : Space → Space} (u : unitInterval) (ha : a ≠ 0)
    (he : ∀ z, evolve h c u a (scale |a| z) = scale |a| (F z))
    (hv : ∀ μ : Plane, MeasurePreserving (fun q : Plane => (F ((μ,q),0)).1.2) volume volume)
    (μ : Plane) : MeasurePreserving (sheet h c u a μ) volume volume := by
  have hb := abs_ne_zero.mpr ha
  convert! conjugate hb (hv (|a|⁻¹ • μ)) using 1
  ext q : 1
  have hh := he ((|a|⁻¹ • μ,multiply |a|⁻¹ q),0)
  rw [show scale |a| ((|a|⁻¹ • μ,multiply |a|⁻¹ q),0) = ((μ,q),0) from
    Prod.ext (Prod.ext (smul_inv_smul₀ hb μ) (multiply_right hb q)) rfl] at hh
  exact congrArg (fun z : Space => z.1.2) hh

theorem sheet_massive (c : ℝ) (u : unitInterval) (ha : a ≠ 0) (μ : Plane) :
    MeasurePreserving (sheet h c u a μ) volume volume := by
  rcases readings h 0 u with rfl | ⟨t,ht,he,_⟩
  · obtain ⟨g⟩ := exists_gauge h.zero c
    exact sheet_preserves h 1 ha (positive_end h ha g)
      (Transport.sector (h.shape g) (fun _ => h.area _)) μ
  apply sheet_preserves h u ha (positive_time h ha c ht he) _ μ
  apply Transport.sector (Optical.shape h.zero ht c)
  intro m
  let p := label (polar o c) m
  have hc := Liouville.continuous p (State.chart o 0) ht
  refine ⟨hc.measurable,Measure.ext fun S hS => ?_⟩
  change (Measure.map (Particle.sheet p (State.chart o 0) t) volume) S = volume S
  rw [Measure.map_apply hc.measurable hS]
  have hl := preserves p (State.chart o 0) ht (hc.measurable hS)
  rw [image_preimage_eq _ (bijective p (State.chart o 0) ht).2] at hl
  exact hl.symm

end
end Tidal.Photon
