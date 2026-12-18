import Tidal.Scale.Chart

open Set Filter Topology Real MeasureTheory
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y l m A σ : ℝ} {E : Set ℝ} {f : ℝ → ℝ}

private theorem ordered (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) :
    (3+x)*|coord x-coord y| ≤ |x-y| ∧ |x-y| ≤ (3+y)*|coord x-coord y| := by
  have hp : 0 < 3+x := by positivity
  have hq : 0 < 3+y := by positivity
  have he := log_le_log hp (by linarith only [h] : 3+x ≤ 3+y)
  have hu := log_le_sub_one_of_pos (div_pos hq hp)
  have hl := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hq.ne' hp.ne',div_sub_one hp.ne',le_div_iff₀ hp] at hu
  rw [log_div hp.ne' hq.ne',div_sub_one hq.ne',le_div_iff₀ hq] at hl
  rw [coord,coord,abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonpos (sub_nonpos.mpr h)]
  constructor <;> linarith only [hu,hl]

/-- Retain both endpoint factors of the logarithmic chart. -/
theorem Calibrated.secants {δ : ℝ} (h : Calibrated A σ E f) (ht : error A ≤ δ)
    (hl : l ∈ E) (hm : m ∈ E) :
    (1-δ)*min (3+f l) (3+f m)*|l-m| ≤ |f l-f m| ∧
    |f l-f m| ≤ (1+δ)*max (3+f l) (3+f m)*|l-m| := by
  have hx := (h.2.2 _ hl).1.1.1
  have hy := (h.2.2 _ hm).1.1.1
  have hv := abs_le.mp ((h.absolute hm hl).trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
  have ha : min (3+f l) (3+f m)*|coord (f l)-coord (f m)| ≤ |f l-f m| ∧
      |f l-f m| ≤ max (3+f l) (3+f m)*|coord (f l)-coord (f m)| := by
    rcases le_total (f l) (f m) with he|he
    · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
      exact ordered hx hy he
    rw [min_eq_right (by linarith),max_eq_left (by linarith),abs_sub_comm,abs_sub_comm (f l)]
    exact ordered hy hx he
  constructor
  · linarith only [ha.1,mul_le_mul_of_nonneg_left hv.1
      (show 0 ≤ min (3+f l) (3+f m) by positivity)]
  linarith only [ha.2,mul_le_mul_of_nonneg_left hv.2
    (show 0 ≤ max (3+f l) (3+f m) by positivity)]

theorem Calibrated.secant (h : Calibrated A σ E f) (ht : error A ≤ 1/32)
    (hl : l ∈ E) (hm : m ∈ E) :
    31/32*min (3+f l) (3+f m)*|l-m| ≤ |f l-f m| ∧
    |f l-f m| ≤ 33/32*max (3+f l) (3+f m)*|l-m| := by
  rw [show (31/32:ℝ) = 1-1/32 by norm_num,show (33/32:ℝ) = 1+1/32 by norm_num]
  exact h.secants ht hl hm

theorem Calibrated.nearby (h : Calibrated A σ E f) (ht : error A ≤ 1/100000)
    (hl : l ∈ E) (hm : m ∈ E) (hx : 0 < x) (ha : |f l-x| ≤ 1/10000) (hb : |f m-x| ≤ 1/10000) :
    9999/10000*(3+x)*|l-m| ≤ |f l-f m| ∧ |f l-f m| ≤ 10001/10000*(3+x)*|l-m| := by
  obtain ⟨hh,hv⟩ := h.secants ht hl hm
  have h₁ : 9999/10000*(3+x) ≤ (1-1/100000)*min (3+f l) (3+f m) := by
    rw [← div_le_iff₀' (by norm_num : (0:ℝ) < (1-1/100000)),le_min_iff]
    constructor <;> rw [div_le_iff₀' (by norm_num)] <;> linarith [(abs_le.mp ha).1,(abs_le.mp hb).1]
  have h₂ : (1+1/100000)*max (3+f l) (3+f m) ≤ 10001/10000*(3+x) := by
    rw [← le_div_iff₀' (by norm_num : (0:ℝ) < (1+1/100000)),max_le_iff]
    constructor <;> rw [le_div_iff₀' (by norm_num)] <;> linarith [(abs_le.mp ha).2,(abs_le.mp hb).2]
  exact ⟨(mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans hh,
    hv.trans (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))⟩

end
end Tidal.Scale
