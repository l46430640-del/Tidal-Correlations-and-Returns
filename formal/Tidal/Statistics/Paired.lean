import Tidal.Statistics.Pointwise
import Tidal.Statistics.Domination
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

private theorem section_mass (hA : ∀ x, MeasurableSet (A x))
    (h : ∀ x, gaussMap ⁻¹' A (T x) = A x) (x : X) :
    gaussMeasure (A (T x)) = gaussMeasure (A x) := by
  rw [← measurePreserving_gaussMap.measure_preimage (hA (T x)).nullMeasurableSet, h]

private theorem section_trivial (hA : ∀ x, MeasurableSet (A x))
    (h : ∀ x, gaussMap ⁻¹' A (T x) = A x) (x : X) :
    gaussMeasure (A x) = 0 ∨ gaussMeasure (A x)ᶜ = 0 := by
  by_cases hx : gaussMeasure (A x) = 0
  · exact Or.inl hx
  right
  have hc := mul_ne_zero hx (ENNReal.ofReal_pos.mpr log_two_pos).ne'
  apply full_section (hA x) hc
  intro w hw
  refine ⟨A (T^[w.length] x),hA _,?_,fun _ hy hm => pullback_word h x w hw hy hm⟩
  have he (n : ℕ) : gaussMeasure (A (T^[n] x)) = gaussMeasure (A x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', section_mass hA h, ih]
  simpa only [he] using gauss_volume_lower (hA (T^[w.length] x))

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
