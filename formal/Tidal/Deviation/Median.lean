import Tidal.Deviation.Matching

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! The phase threshold defines a fair bit, even though adjacent bits
need not be independent. We center the mismatch of two bits by 1/2. -/

theorem centered {A : Set Pair} (hA : MeasurableSet A)
    (hs : ∀ᵐ p ∂invariant, ∀ᶠ k in atTop, ∀ q, Valid q → Same k k p q → (p ∈ A ↔ q ∈ A)) :
    Test (fun p => A.indicator (fun _ => (1:ℝ)) p-invariant.real A) := by
  constructor
  · exact (measurable_const.indicator hA).sub measurable_const
  · intro p
    have hu : invariant.real A ≤ 1 := measureReal_le_one
    have hl : 0 ≤ invariant.real A := measureReal_nonneg
    rw [abs_le]
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp]; constructor <;> linarith
    rw [indicator_of_notMem hp]; constructor <;> linarith
  · rw [integral_sub ((integrable_const _).indicator hA) (integrable_const _),integral_const,
      probReal_univ,one_smul]
    exact sub_eq_zero.mpr (integral_indicator_one hA)
  filter_upwards [hs] with p hp
  filter_upwards [hp] with k hk q hq he
  simp only [indicator,hk q hq he]

def median := √2-1
def bit (x : ℝ) : Bool := decide (x < median)
def unequal := {p : Pair | bit p.1 ≠ bit p.2}
def mismatch (p : Pair) := if bit p.1 ≠ bit p.2 then (1:ℝ) else 0
def error (p : Pair) := mismatch p-1/2

theorem unequal_eq : unequal = (cell true ×ˢ cell false) ∪ (cell false ×ˢ cell true) := by
  ext p
  simp only [unequal,mem_ofPred_eq,mem_union,mem_prod,cell,mem_compl_iff,mem_Iio,bit,median]
  by_cases h : p.1 < √2-1 <;> by_cases h' : p.2 < √2-1 <;> simp [h,h']

theorem measurable_unequal : MeasurableSet unequal := by
  rw [unequal_eq]
  exact ((measurable_cell _).prod (measurable_cell _)).union
    ((measurable_cell _).prod (measurable_cell _))

theorem half : invariant.real unequal = 1/2 := by
  have hd : Disjoint (cell true ×ˢ cell false) (cell false ×ˢ cell true) :=
    disjoint_left.mpr fun _ h h' => h'.1 h.1
  rw [unequal_eq,measureReal_union hd ((measurable_cell _).prod (measurable_cell _))]
  simp only [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,fair]
  norm_num

theorem Agree.distance {x y : ℝ} {k : ℕ} (he : Agree k x y) (hx : Point x) (hy : Point y) :
    |x-y| ≤ (1/4:ℝ)^(k/2) := by
  have h := gaussCode_prefix_distance (a := digits x) (b := digits y) (n := k)
    (congrArg Subtype.val (same_word.mp he))
  rwa [hx.code,hy.code] at h

theorem off (a : ℝ) : ∀ᵐ x ∂gaussMeasure, x ≠ a := by
  apply gaussMeasure_absolutelyContinuous.ae_le
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem stable_lt {a : ℝ} :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ k in atTop, ∀ y, Point y → Agree k x y → (x < a ↔ y < a) := by
  filter_upwards [off a,ae_gaussMeasure_mem_unit,ae_gaussMeasure_irrational] with x hx hu hi
  filter_upwards [gauss_diameter_tendsto_zero.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr hx))]
    with k hk y hy he
  have hd := abs_lt.mp ((he.distance ⟨hu,hi⟩ hy).trans_lt hk)
  rcases hx.lt_or_gt with h|h
  · rw [abs_of_neg (sub_neg.mpr h)] at hd
    exact iff_of_true h (by linarith)
  rw [abs_of_pos (sub_pos.mpr h)] at hd
  exact iff_of_false h.not_gt (by linarith)

theorem error_test : Test error := by
  have hs : ∀ᵐ p ∂invariant, ∀ᶠ k in atTop,
      ∀ q, Valid q → Same k k p q → (p ∈ unequal ↔ q ∈ unequal) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (stable_lt (a := median)),
      Measure.quasiMeasurePreserving_snd.ae (stable_lt (a := median))] with p hp hq
    filter_upwards [hp,hq] with k h1 h2 q hv he
    simp only [unequal,mem_ofPred_eq,bit,h1 _ hv.1 he.1,h2 _ hv.2 he.2]
  have h := centered measurable_unequal hs
  rw [half] at h
  convert h using 1
  ext p
  by_cases he : bit p.1 = bit p.2 <;> simp [error,mismatch,indicator,unequal,he]

theorem robust_bits : ∀ᵐ p ∂area, Robust error p := error_test.robust

theorem exponential_bits {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ᶠ n in atTop, area (dev error δ n) ≤ ENNReal.ofReal (exp (-c*n)) :=
  error_test.exponential hδ

theorem Matching.positive {s t : ℕ → Finset ℕ} (h : Matching s t) :
    ∀ᶠ n in atTop, 0 < (s n).card := by
  filter_upwards [h.few.eventually_lt_const one_pos,eventually_gt_atTop (0:ℕ)] with n hn hp
  rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ))] at hn
  exact Nat.cast_pos (α := ℝ) |>.mp (by linarith)

theorem matched_bits : ∀ᵐ p ∂area, ∀ s t, Matching s t →
    Tendsto (fun n => matched mismatch p n (s n) (t n)/(s n).card) atTop (𝓝 (1/2)) := by
  filter_upwards [robust_bits] with p hp s t hs
  have hv := (hp s t hs).add_const (1/2:ℝ)
  rw [zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [hs.positive] with n hn
  have he : matched error p n (s n) (t n) = matched mismatch p n (s n) (t n) - (s n).card/2 := by
    simp only [matched,total,sample,error,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    ring
  rw [he]
  field_simp
  ring

theorem sum_error (p : Pair) (n : ℕ) :
    diagSum error p n = diagSum mismatch p n-(n:ℝ)/2 := by
  simp only [diagSum,error,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end
end Tidal.Deviation
