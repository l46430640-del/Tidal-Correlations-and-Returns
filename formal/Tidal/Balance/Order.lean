import Tidal.Balance.Measure

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

variable {A B : Set ℝ} {f : ℝ → ℝ} {h p c : ℝ}

/-- The comparison in all continued fraction pasts survives each of
the observation laws. -/
structure Past (f : ℝ → ℝ) : Prop extends Law f where
  cmp : ∀ {A B : Set ℝ} {c : ℝ}, MeasurableSet A → MeasurableSet B → 0 ≤ c →
    (∀ p ∈ I, load (ray p) A ≤ c*load (ray p) B) → load f A ≤ c*load f B

theorem convert_score (hA : MeasurableSet A) (p : ℝ) :
    score p A = load (ray p) A/(2*log 2) := by
  rw [score,← integral_indicator hA]
  have hm := measurable_gaussWeight.ennreal_ofReal
  rw [γ,gaussMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),load,← integral_div,
    ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [inside] with x hx
  rw [ENNReal.toReal_ofReal (gaussWeight_pos hx.1.le).le,smul_eq_mul]
  by_cases hv : x ∈ A
  · have := hx.1
    have := log_two_pos
    rw [indicator_of_mem hv,indicator_of_mem hv,gaussWeight,kernel,ray]
    by_cases he : 1+p*x = 0
    · simp [he]
    field_simp
  simp [hv]

theorem Past.below (hf : Past f) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (he : Below A B) : load f A ≤ load f B := by
  suffices load f A ≤ 1*load f B by simpa using this
  apply hf.cmp hA hB zero_le_one
  intro p hp
  have hi := he p hp
  rw [convert_score hA,convert_score hB,div_le_div_iff_of_pos_right (by positivity)] at hi
  simpa using hi

theorem compare {a b : Bool} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : ∀ x ∈ A, bit x = b) (hb : ∀ x ∈ B, bit x = b) (hc : 0 ≤ c)
    (he : ∀ p ∈ I, load (ray p) A ≤ c*load (ray p) B) :
    ∀ p ∈ I, load (ray p) (prepend a A) ≤ c*load (ray p) (prepend a B) := by
  have hu : ∀ p ∈ I, score p A ≤ c*score p B := by
    intro p hp
    rw [convert_score hA,convert_score hB,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    exact he _ hp
  intro p hp
  have hi := compare_prepend hc hu a hA hB ha hb _ hp
  rwa [convert_score (measurable a hA),convert_score (measurable a hB),← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity)] at hi

theorem flat_past : Past flat := by
  refine ⟨flat_law,fun _ _ _ he => ?_⟩
  have hh : ray 0 = flat := by ext; simp [ray,flat]
  simpa only [hh] using he 0 (by simp [I])

theorem row_past (hh : 1 ≤ h) : Past (row h) := by
  refine ⟨row_law hh,fun {_ _ c} _ _ _ he => ?_⟩
  have hp : 1/h ∈ I := ⟨by positivity,(div_le_one (by positivity)).mpr hh⟩
  have hi : row h = fun x => 1/h^2*ray (1/h) x := by
    ext x
    unfold ray row
    rw [show 1+1/h*x = (h+x)/h by field_simp,div_pow]
    field_simp
  rw [hi,load_mul,load_mul,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (he _ hp) (by positivity)

theorem pool_past : Past pool := by
  refine ⟨pool_law,fun {A B c} hA hB hc he => ?_⟩
  unfold pool
  rw [load_mul,load_mul,mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  refine hasSum_le (fun i => ?_) (bank_sum (by norm_num) A) ((bank_sum (by norm_num) B).mul_left c)
  exact (row_past (by linarith [Nat.cast_nonneg (α := ℝ) i] : 1 ≤ (3:ℝ)+i)).cmp hA hB hc he

end
end Tidal.Balance
