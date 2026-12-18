import Tidal.Guess.Next
import Tidal.Spelling.Metric

open Set Filter Topology Real MeasureTheory
namespace Tidal.Guess
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling
open Subsequence (letter)
open Echo (splitAt)
open Scale (D D_zero D_pos prefix_difference)

variable {y z t : ℝ} {p : ℕ} {A : Set ℝ}

/-- The terminal one, with all digits strictly before it specified. -/
def cell (y : ℝ) (p : ℕ) := {z | Point z ∧ z ∈ cyl y p ∧ letter z p = true}

theorem cell_meas (y : ℝ) (p : ℕ) : MeasurableSet (cell y p) := by
  have hi : MeasurableSet {z : ℝ | Irrational z} :=
    (Set.countable_range (Rat.cast : ℚ → ℝ)).measurableSet.compl
  exact (measurableSet_Ioo.inter hi).inter ((measurableSet_gaussCylinder _).inter
    (measurableSet_eq_fun (mbit.comp (measurable_gaussMap.iterate _)) measurable_const))

def place (y : ℝ) (p : ℕ) (z : ℝ) := (-1:ℝ)^p*(z-branch y p 0)*Q y p^2

theorem place_dist (y : ℝ) (p : ℕ) (z w : ℝ) :
    |place y p z-place y p w| = Q y p^2*|z-w| := by
  rw [place,place,← sub_mul,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_mul,abs_pow,
    abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (sq_nonneg (Q y p)),mul_comm]

theorem place_eq (y : ℝ) (p : ℕ) (ht : 0 < t) :
    place y p (branch y p t) = 1/(1/t+past y p) := by
  have hq := Q_pos y p
  have hh := D_pos y p ht.le
  have he : D y p t = Q y p+(gaussDenoms (digits y) p).2*t := rfl
  rw [place,prefix_difference y p le_rfl ht.le,sub_zero,D_zero,past]
  have hp := (past_range y p).1
  unfold past at hp
  rw [he] at hh ⊢
  field_simp

private theorem capacity (y : ℝ) (p : ℕ) :
    ENNReal.ofReal (1/(2+median+past y p)) ≤ ENNReal.ofReal (Q y p^2)*volume (cell y p) := by
  let A := {z ∈ cyl y p | letter z p = true}
  have ha : volume A = volume (cell y p) := by
    apply measure_congr
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp point_ae] with z hz
    exact propext ⟨fun hh => ⟨hz (cyl_sub (word y p) hh.1),hh⟩,fun h => h.2⟩
  rw [← ha,← sub_zero (1/(2+median+past y p)),← Real.volume_Ioo]
  refine le_trans (b := volume (place y p '' A)) (measure_mono ?_)
    (Section.length_upper (sq_nonneg _) (fun _ _ _ _ => (place_dist ..).le))
  rintro t ⟨ht,hu⟩
  have hp := (past_range y p).1
  have hh := Fluctuation.mark.1
  have he : 1/median < 1/t-past y p := by
    have hv := one_div_lt_one_div_of_lt ht hu
    rw [one_div_one_div,← Fluctuation.mark.2.2] at hv
    linarith
  let x := 1/(1/t-past y p)
  have hx : 0 < x := one_div_pos.mpr ((one_div_pos.mpr hh).trans he)
  have hv : x < median := by
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (one_div_pos.mpr hh) he
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx,hv.trans_le (threshold.1.2.trans (by norm_num))⟩
  have hc := cancel_word (word y p).val (word y p).property.2 hi
  rw [(word y p).property.1] at hc
  refine ⟨branch y p x,⟨⟨x,hi,rfl⟩,?_⟩,?_⟩
  · change bit (gaussMap^[p] (gaussWord _ x)) = true
    exact (congrArg bit hc).trans (decide_eq_true hv)
  rw [place_eq y p hx]
  simp only [x,one_div_one_div,sub_add_cancel]

theorem portion (h : A ⊆ cell y p) (v : Bool) (hv : ∀ z ∈ A, letter z (p+1) = v) :
    volume A ≤ ENNReal.ofReal 0.656 * volume (cell y p) := by
  obtain ⟨U,hu,hs⟩ := next_area (past_range y p) v
  have hp := Q_pos y p
  have ha : place y p '' A ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hh,hc,hb⟩ := h hz
    have he : branch y p (gaussMap^[p] z) = z := by
      change gaussWord (word y p).val _ = _
      rw [← hh.eq_word hc,hh.prefix]
    rw [← he,place_eq y p (hh.iter p).1.1]
    exact hs _ (hh.iter p) (of_decide_eq_true hb) (by
      rw [← Function.iterate_succ_apply' gaussMap p]
      exact hv _ hz)
  have hi := (Section.length_lower (f := place y p) (sq_pos_of_pos hp)
    (fun _ (_ : _ ∈ A) _ _ => (place_dist ..).ge)).trans ((measure_mono ha).trans hu)
  rw [ENNReal.ofReal_mul (by norm_num)] at hi
  have he := hi.trans (mul_le_mul_right (capacity y p) _)
  rw [mul_left_comm (ENNReal.ofReal 0.656)] at he
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp he

end
end Tidal.Guess
