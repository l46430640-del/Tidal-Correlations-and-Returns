import Tidal.Window.Geometry

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

namespace Span

/-- B is the time left at the announcement divided by that at the bit. -/
structure Indicates (q B : ℝ) : Prop where
  range : q ∈ Ioo (1:ℝ) 2
  gain : 1 < B
  lower : sweepRatio q < B^5
  upper : B^3 < sweepRatio q^2

variable {q B : ℝ}

theorem strict : StrictMonoOn sweepRatio (Ioo (1:ℝ) 2) := by
  intro a ha b hb hab
  have hd {t : ℝ} (h : t ∈ Ioo (1:ℝ) 2) :
      0 < (2-t)*(2*t+1) := mul_pos (sub_pos.mpr h.2) (by linarith only [h.1])
  rw [sweepRatio,sweepRatio,div_lt_div_iff₀ (hd ha) (hd hb)]
  linarith only [mul_pos (sub_pos.mpr hab) (add_pos
    (mul_pos (zero_lt_one.trans ha.1) (zero_lt_one.trans hb.1)) one_pos)]

theorem near (h : q ∈ Ioo (1:ℝ) 2) (hl : q < √2) : sweepRatio q < 14/5 := by
  have hh : √2 < 99/70 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  refine (strict h (b := 99/70) (by norm_num) (hl.trans hh)).trans ?_
  norm_num [sweepRatio]

theorem far (h : q ∈ Ioo (1:ℝ) 2) (hu : √2 ≤ q) : 8/3 < sweepRatio q := by
  have hh : 7/5 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine lt_trans ?_ (strict (a := 7/5) (by norm_num) h (hh.trans_le hu))
  norm_num [sweepRatio]

theorem Indicates.before (h : Indicates q B) (hl : q < √2) :
    1-1/B < 499/1000 := by
  have hb := zero_lt_one.trans h.gain
  have hh := h.upper.trans (pow_lt_pow_left₀ (near h.range hl)
    (zero_le_one.trans (ratio_gt h.range.1 h.range.2).le) (by decide : 2 ≠ 0))
  have ht : B < 199/100 := lt_of_not_ge fun hn => by
    have := pow_le_pow_left₀ (by norm_num) hn 3
    linarith only [this,hh]
  rw [sub_lt_comm,lt_div_iff₀ hb]
  linarith only [ht]

theorem Indicates.after (h : Indicates q B) (hu : √2 ≤ q) :
    17/100 < 1-1/B := by
  have hb := zero_lt_one.trans h.gain
  have ht : 121/100 < B := lt_of_not_ge fun hn => by
    have := pow_le_pow_left₀ hb.le hn 5
    linarith only [far h.range hu,h.lower,this]
  rw [lt_sub_comm,div_lt_iff₀ hb]
  linarith only [ht]

theorem odds_bracket (h : q ∈ Ioo (1:ℝ) 2) :
    5+7*(q-1) < 5*sweepRatio q*(2-q) ∧ 3*sweepRatio q*(2-q) < 3+5*(q-1) := by
  have hd : 0 < 2*q+1 := by linarith only [h.1]
  rw [sweepRatio,mul_assoc,mul_assoc 3,div_mul_eq_div_div,div_right_comm,
    div_mul_cancel₀ _ (sub_pos.mpr h.2).ne',
    ← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hd,div_lt_iff₀ hd]
  exact ⟨by linarith only [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)],
    by linarith only [sq_pos_of_pos (sub_pos.mpr h.1)]⟩

theorem Indicates.minimum (h : Indicates q B) : 2/5*(q-1) < 1-1/B := by
  have hb := zero_lt_one.trans h.gain
  have ha : 5+7*(q-1) < 5*B^5*(2-q) :=
    (odds_bracket h.range).1.trans (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left h.lower (by norm_num)) (sub_pos.mpr h.range.2))
  have hp : 0 < 3*B^5-2*(B^4+B^3+B^2+B)+7 := by
    have ht := sub_pos.mpr h.gain
    linarith only [sq_nonneg (4*(B-1)-1),pow_pos ht 3,pow_pos ht 4,pow_pos ht 5]
  rw [lt_sub_comm,div_lt_iff₀ hb,← mul_lt_mul_iff_left₀ (by positivity : 0 < 5*B^5+7)]
  linarith only [mul_lt_mul_of_pos_right ha hb,mul_pos (sub_pos.mpr h.gain) hp]

theorem Indicates.maximum (h : Indicates q B) : 1-1/B < 16/9*(q-1) := by
  have hb := zero_lt_one.trans h.gain
  have hx : 1 < √B := Real.lt_sqrt_of_sq_lt (by simpa using h.gain)
  have hv := zero_lt_one.trans hx
  have hu : (√B)^3 < sweepRatio q := by
    apply (sq_lt_sq₀ (by positivity) (zero_le_one.trans (ratio_gt h.range.1 h.range.2).le)).mp
    rw [← pow_mul,mul_comm 3, pow_mul,sq_sqrt hb.le]
    exact h.upper
  have ha : 3*(√B)^3*(2-q) < 3+5*(q-1) :=
    lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hu (by norm_num))
      (sub_pos.mpr h.range.2)) (odds_bracket h.range).2
  rw [sub_lt_comm,lt_div_iff₀ hb,← sq_sqrt hb.le,
    ← mul_lt_mul_iff_left₀ (by positivity : 0 < 3*(√B)^3+5)]
  linarith only [mul_lt_mul_of_pos_right ha (sq_pos_of_pos hv),
    mul_pos (sq_pos_of_pos (sub_pos.mpr hx))
      (show 0 < 7*(√B)^3+14*(√B)^2+30*√B+15 by positivity)]

theorem Indicates.long (h : Indicates q B) : (1/B)^5 < 2-q := by
  obtain ⟨hl,hr⟩ := h.range
  rw [div_pow,one_pow,div_lt_iff₀ (pow_pos (zero_lt_one.trans h.gain) _)]
  apply lt_trans _ (mul_lt_mul_of_pos_left h.lower (sub_pos.mpr hr))
  rw [sweepRatio,← mul_div_assoc,mul_div_mul_left _ _ (sub_pos.mpr hr).ne',
    lt_div_iff₀ (by linarith only [hl])]
  nlinarith only [hl]

end Span

end
end Tidal.Letter
