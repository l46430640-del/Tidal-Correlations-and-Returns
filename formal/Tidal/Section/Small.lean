import Tidal.Section.Late

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

variable {c C T : ℝ} {u : Base} {l σ : ℝ}

theorem weight_pos (hc : 0 < c) (hC : 0 < C) (ht : 2 ≤ T) :
    0 < weight c C T := by
  have := log_pos (one_lt_two.trans_le ht)
  unfold weight
  positivity

theorem separated (hc : 0 < c) (hC : 0 < C) (hl : l ∈ E c C u) :
    2 ≤ weight c C (u 0) * r u l := by
  let x := Selection.datum u l
  have h : Density c C x := initial hl
  have hu := h.crossing rfl
  have ha := one_lt_two.trans_le h.time
  have hp := zero_lt_one.trans ha
  have hv := log_pos ha
  have hw := weight_pos hc hC h.time
  have hg : gap x ≤ State.h x := le_of_sq_le_sq
    (by linarith only [(gap_sq (x := x) rfl).1,sq_nonneg (speed x)]) (hpos _).le
  have hh : 0 < State.h x+gap x := add_pos_of_pos_of_nonneg (hpos _) (sqrt_nonneg _)
  change 2 ≤ weight c C (x 0) * (speed x/(State.h x+gap x))
  rw [← mul_div_assoc,le_div_iff₀ hh]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu.speed hw.le)
  have he : weight c C (x 0)*low c (x 0) = 4*(C/x 0) := by
    unfold weight low
    field_simp
  rw [he]
  linarith only [hg,h.energy]

theorem slope_near (hs : σ = 1 ∨ σ = -1) (hl : l ∈ sheet c C σ u) :
    |slope u l+σ| ≤ 2*Real.exp (-Xi (u 0)) := by
  let x := Selection.datum u l
  have hp := (abs_nonneg _).trans_lt (gap_strict (x := x) rfl)
  apply close hs hl.2
  rw [slope,abs_div,abs_of_pos hp,le_div_iff₀ hp]
  exact ((initial hl.1).crossing rfl).side

theorem Large.tiny (h : Large c C T) : 3*Real.exp (-Xi T) ≤ 1/2 := by
  have ht := log_pos (one_lt_two.trans_le h.time)
  have hv : 6 ≤ Xi T := (le_div_iff₀ (by positivity : 0 < log T^2)).mpr h.unit
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (Xi T)]

theorem Large.budget (h : Large c C T) (hc : 0 < c) (hC : 0 < C) :
    weight c C T*Real.exp (-T) ≤ 1 ∧
    2*(weight c C T)^2*Real.exp (-T) ≤ Real.exp (-Xi T) := by
  have ht := zero_lt_one.trans (one_lt_two.trans_le h.time)
  have hw := weight_pos hc hC h.time
  have he : weight c C T ≤ T := by linarith only [h.lapse,hw]
  have ha : Xi T ≤ T/2 := by
    have hl := log_pos (one_lt_two.trans_le h.time)
    apply div_le_div_of_nonneg_left ht.le (by norm_num)
    nlinarith only [h.logs]
  constructor
  · rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [he,add_one_le_exp T]
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le he 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans (h.exp.trans (exp_le_exp.mpr (by linarith)))

end
end Tidal.Section
