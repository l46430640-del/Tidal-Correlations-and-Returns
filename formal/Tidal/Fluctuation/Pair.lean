import Tidal.Fluctuation.Moment
import Tidal.Mixing.Weighted

open Set Filter Topology Real
namespace Tidal.Fluctuation
noncomputable section
open BianchiIX MeasureTheory Mixing
open scoped ENNReal Classical

variable {n : ℕ} {s t : ℝ}

open Deviation (Pair area invariant)

/-- One changed letter on either side costs at most s. -/
structure Sensitive (n : ℕ) (s : ℝ) (g : Pair → ℝ) : Prop where
  meas : Measurable g
  unit : ∀ p, g p ∈ I
  bound : ∀ x x' y y', |g (x,y)-g (x',y')| ≤ s*(hamming n x x'+hamming n y y')

variable {g : Pair → ℝ}

theorem bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (hm : Measurable g) (hu : ∀ p, g p ∈ I) : Integrable g μ :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (hu p).1]; exact (hu p).2)

theorem Sensitive.int (h : Sensitive n s g) : Integrable g invariant :=
  bounded h.meas h.unit

def average (g : Pair → ℝ) (x : ℝ) := ∫ y, g (x,y) ∂γ

theorem Sensitive.section_test (h : Sensitive n s g) (x : ℝ) : Test (fun y => g (x,y)) :=
  ⟨h.meas.comp measurable_prodMk_left,fun _ _ => h.unit _⟩

theorem Sensitive.section_stable (h : Sensitive n s g) (hs : 0 ≤ s) (x : ℝ) :
    Stable n s (fun y => g (x,y)) := by
  refine ⟨h.section_test x,fun y _ z _ => ?_⟩
  refine (h.bound x x y z).trans (mul_le_mul_of_nonneg_left ?_ hs)
  rw [hamming_self,zero_add]
  exact le_add_of_nonneg_left (add_nonneg (by positivity) (cut_range _ _).1)

theorem Sensitive.marginal (h : Sensitive n s g) (hs : 0 ≤ s) :
    Stable n s (average g) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (StronglyMeasurable.integral_prod_right (ν := γ) (f := fun x y => g (x,y))
      h.meas.stronglyMeasurable).measurable
  · intro x _
    refine ⟨integral_nonneg (fun y => (h.unit (x,y)).1),?_⟩
    have hh := integral_mono (h.section_test x).integrable (integrable_const (1:ℝ))
      (fun y => (h.unit (x,y)).2)
    simpa only [average,integral_const,probReal_univ,one_smul] using hh
  intro x _ z _
  rw [average,average,← integral_sub (h.section_test x).integrable (h.section_test z).integrable,
    ← Real.norm_eq_abs]
  have he : ∀ᵐ y ∂γ, ‖g (x,y)-g (z,y)‖ ≤ s*hamming n x z := by
    refine .of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    simpa only [hamming_self,add_zero] using h.bound x z y y
  have hb := norm_integral_le_of_norm_le_const he
  rw [probReal_univ,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg (by positivity) (cut_range _ _).1)) hs)

def laplace (t : ℝ) (g : Pair → ℝ) (p : Pair) := exp (t*g p-|t|)

theorem Sensitive.tilt_int (h : Sensitive n s g) (t : ℝ) :
    Integrable (laplace t g) invariant := by
  refine bounded (measurable_const.mul h.meas |>.sub measurable_const).exp (fun p => ?_)
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr
    ((mul_le_mul_of_nonneg_right (le_abs_self t) (h.unit p).1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (h.unit p).2)))⟩

theorem Sensitive.moment (h : Sensitive n s g) (hs : 0 ≤ s) (ht : |t| *(10*s) ≤ 1) :
    (∫ p, laplace t g p ∂invariant) ≤
      exp (t*(∫ p, g p ∂invariant)-|t|+2*(n*(|t| *(10*s))^2+1)) := by
  have ha := h.marginal hs
  let v := n*(|t| *(10*s))^2+1
  have hh : (fun x => ∫ y, laplace t g (x,y) ∂γ) ≤
      fun x => exp v * tilt t (average g) x := by
    intro x
    apply ((h.section_stable hs x).moment hs ht).trans_eq
    dsimp only [tilt,average]
    rw [← exp_add]
    congr 1
    unfold v
    ring
  rw [integral_prod _ (h.tilt_int _),integral_prod _ h.int]
  have he := integral_mono (h.tilt_int t).integral_prod_left
    ((test_tilt ha.toTest t).integrable.const_mul (exp v)) hh
  rw [integral_const_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (ha.moment hs ht) (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  congr 1
  unfold v average
  ring

end
end Tidal.Fluctuation
