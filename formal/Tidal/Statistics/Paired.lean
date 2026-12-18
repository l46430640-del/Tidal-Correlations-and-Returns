import Tidal.Statistics.Pointwise
import BianchiIX.Statistics.GaussErgodic
import Mathlib.MeasureTheory.Measure.Prod
open BianchiIX Filter MeasureTheory Set
open scoped Topology ENNReal

/-!
Ergodicity of the product of an arbitrary ergodic probability system with
the Gauss map. Every section of an invariant set has the same Gauss mass
as its successor. Cylinder distortion forces that mass to be zero or one.
-/

namespace Tidal
noncomputable section
variable {X : Type*} {T : X → X} {A : X → Set ℝ}

private theorem pullback_word (h : ∀ x, gaussMap ⁻¹' A (T x) = A x)
    (x : X) (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hm : y ∈ A (T^[w.length] x)) : gaussWord w y ∈ A x := by
  induction w generalizing x with
  | nil => exact hm
  | cons a w ih =>
    have hw' : ∀ b ∈ w, 1 ≤ b := fun b hb => hw b (by simp [hb])
    rw [← h x, mem_preimage]
    change gaussMap (gaussInv a (gaussWord w y)) ∈ _
    rw [gaussMap_gaussInv_nat (gaussWord_mem_open_unit w hw' hy) (hw a (by simp))]
    rw [List.length_cons, Function.iterate_succ_apply] at hm
    exact ih (T x) hw' hm

private theorem mass_lower {s : Set ℝ} (hs : MeasurableSet s) :
    gaussMeasure s * ENNReal.ofReal (Real.log 2) ≤ volume (Ioo (0 : ℝ) 1 ∩ s) := by
  have h := Measure.le_iff'.mp gaussMeasure_bounds.2 s
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, inter_comm] at h
  refine (mul_le_mul_left h _).trans ?_
  rw [mul_right_comm, ← ENNReal.ofReal_mul (one_div_pos.mpr log_two_pos).le,
    one_div_mul_cancel log_two_pos.ne', ENNReal.ofReal_one, one_mul]

private theorem section_mass (hA : ∀ x, MeasurableSet (A x))
    (h : ∀ x, gaussMap ⁻¹' A (T x) = A x) (x : X) :
    gaussMeasure (A (T x)) = gaussMeasure (A x) := by
  rw [← measurePreserving_gaussMap.measure_preimage (hA (T x)).nullMeasurableSet, h]

private theorem section_trivial (hA : ∀ x, MeasurableSet (A x))
    (h : ∀ x, gaussMap ⁻¹' A (T x) = A x) (x : X) :
    gaussMeasure (A x) = 0 ∨ gaussMeasure (A x)ᶜ = 0 := by
  let U := Ioo (0 : ℝ) 1
  let B := U ∩ A x
  let c := gaussMeasure (A x) * ENNReal.ofReal (Real.log 2)
  have hB : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [U]) (measure_mono (show B ⊆ U from inter_subset_left))
  let : (volume.restrict B).Regular := Measure.Regular.restrict_of_measure_ne_top hB
  have hc (n : ℕ) : c ≤ volume (U ∩ A (T^[n] x)) := by
    have he : gaussMeasure (A (T^[n] x)) = gaussMeasure (A x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', section_mass hA h, ih]
    simpa only [he] using mass_lower (hA (T^[n] x))
  have dom : ((1 / 2 : ℝ≥0∞) * c) • volume.restrict U ≤ volume.restrict B := by
    apply measure_le_of_gaussCylinder_bounds
    · apply Measure.ae_smul_measure_le
      exact (ae_restrict_mem measurableSet_Ioo).and
        (volume_restrict_absolutelyContinuous_gaussMeasure.ae_le ae_gaussMeasure_irrational)
    intro w _ hw
    have hwU : gaussCylinder w ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact gaussWord_mem_open_unit w hw hy
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_gaussCylinder w),
      Measure.restrict_apply (measurableSet_gaussCylinder w), inter_eq_left.mpr hwU, mul_right_comm]
    refine (mul_le_mul_right (hc w.length) _).trans ?_
    refine (gaussWord_image_measure_ge w hw
      (measurableSet_Ioo.inter (hA (T^[w.length] x))) inter_subset_left).trans ?_
    apply measure_mono
    rintro _ ⟨y, ⟨hy, hm⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, gaussWord_mem_open_unit w hw hy, pullback_word h x w hw hy hm⟩
  have hempty : (A x)ᶜ ∩ B = ∅ := by
    ext y
    simp only [B, mem_inter_iff, mem_compl_iff, mem_empty_iff_false]
    tauto
  have hz := Measure.le_iff'.mp dom (A x)ᶜ
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (s := B) (hA x).compl, hempty,
    measure_empty] at hz
  rcases mul_eq_zero.mp (le_antisymm hz bot_le) with hzero | hzero
  · have hcz : c = 0 := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
    exact Or.inl ((mul_eq_zero.mp hcz).resolve_right (ENNReal.ofReal_pos.mpr log_two_pos).ne')
  · exact Or.inr (gaussMeasure_absolutelyContinuous hzero)

private theorem null_of_sections [MeasurableSpace X] {μ : Measure X} {E : Set (X × ℝ)}
    (hE : MeasurableSet E) (h : ∀ᵐ x ∂μ, gaussMeasure (Prod.mk x ⁻¹' E) = 0) :
    μ.prod gaussMeasure E = 0 := by
  rw [Measure.prod_apply hE]
  exact (lintegral_congr_ae (g := fun _ => 0) h).trans (lintegral_zero)

theorem ergodic_prod_gauss [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) :
    Ergodic (Prod.map T gaussMap) (μ.prod gaussMeasure) := by
  refine ⟨hT.toMeasurePreserving.prod measurePreserving_gaussMap, ?_⟩
  constructor
  intro E hE hi
  let F := fun x : X => Prod.mk x ⁻¹' E
  have hF (x : X) : MeasurableSet (F x) := measurable_prodMk_left hE
  have step (x : X) : gaussMap ⁻¹' F (T x) = F x :=
    congrArg (fun s => Prod.mk x ⁻¹' s) hi
  let Z := {x | gaussMeasure (F x) = 0}
  have hZ : MeasurableSet Z :=
    (measurable_measure_prodMk_left (ν := gaussMeasure) hE) (measurableSet_singleton 0)
  have inv : T ⁻¹' Z = Z := by
    ext x
    change gaussMeasure (F (T x)) = 0 ↔ gaussMeasure (F x) = 0
    rw [section_mass hF step]
  have hz : μ.prod gaussMeasure E = 0 ∨ μ.prod gaussMeasure Eᶜ = 0 := by
    rcases hT.toPreErgodic.ae_mem_or_ae_notMem hZ inv with h | h
    · exact Or.inl (null_of_sections hE h)
    right
    apply null_of_sections hE.compl
    filter_upwards [h] with x hx
    exact (section_trivial hF step x).resolve_left hx
  simpa [eventuallyConst_set'] using hz

theorem ergodic_pair :
    Ergodic (Prod.map gaussMap gaussMap) (gaussMeasure.prod gaussMeasure) :=
  ergodic_prod_gauss ergodic_gaussMap

/-- A sequence of targets may vary arbitrarily in time. For the product map,
every tail event still has probability zero or one. Apply the section argument
first with the time and the other orbit as parameters, then with time alone. -/
theorem gauss_tail_pair {E : ℕ → Set (ℝ × ℝ)} (hE : ∀ i, MeasurableSet (E i))
    (hi : ∀ i, Prod.map gaussMap gaussMap ⁻¹' E (i+1) = E i) (n : ℕ) :
    gaussMeasure.prod gaussMeasure (E n) = 0 ∨ gaussMeasure.prod gaussMeasure (E n)ᶜ = 0 := by
  let F := fun z : ℕ × ℝ => Prod.mk z.2 ⁻¹' E z.1
  let S := fun z : ℕ × ℝ => (z.1+1,gaussMap z.2)
  have hF (z) : MeasurableSet (F z) := measurable_prodMk_left (hE _)
  have step (z) : gaussMap ⁻¹' F (S z) = F z :=
    congrArg (fun s => Prod.mk z.2 ⁻¹' s) (hi z.1)
  let Z (i : ℕ) := {x | gaussMeasure (F (i,x)) = 0}
  have hZ (i) : MeasurableSet (Z i) :=
    (measurable_measure_prodMk_left (ν := gaussMeasure) (hE i)) (measurableSet_singleton _)
  have inv : ∀ i, gaussMap ⁻¹' Z (i+1) = Z i := by
    intro i
    ext x
    change gaussMeasure (F (S (i,x))) = 0 ↔ gaussMeasure (F (i,x)) = 0
    rw [section_mass hF step]
  rcases section_trivial (T := Nat.succ) hZ inv n with h | h
  · right
    apply null_of_sections (hE n).compl
    have he : ∀ᵐ x ∂gaussMeasure, x ∉ Z n := ae_iff.mpr (by simpa)
    filter_upwards [he] with x hx
    exact (section_trivial hF step (n,x)).resolve_left hx
  · left
    exact null_of_sections (hE n) (show ∀ᵐ x ∂gaussMeasure, x ∈ Z n from ae_iff.mpr h)

end
end Tidal
