import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Complex
open scoped ComplexConjugate

/-!
Trace algebra for the two real cuts of the complex speciality index.
For the normalized trace-free triple (-(1+z),1,z), put X = |z|^2 and
Y = |1+z|^2. Both the imaginary part and the possible pole factor over
real polynomials in X and Y.
-/

namespace Tidal.Cuts
noncomputable section

def traces (a b c : ℂ) := 6 * (a^3+b^3+c^3)^2 / (a^2+b^2+c^2)^3
def value (w : ℂ) := ((27/4 : ℝ) : ℂ) * (w^2/(1+w)^3)
def S (z : ℂ) := value (z*(1+z))
def X (z : ℂ) := normSq z
def Y (z : ℂ) := normSq (1+z)
def D (z : ℂ) := normSq (1+z*(1+z))

theorem denom (z : ℂ) :
    2*D z = (X z-Y z)^2 + (X z-1)^2 + (Y z-1)^2 := by
  simp [D, X, Y, normSq_apply]
  ring

theorem nonpole {z : ℂ} (h : 1 < X z) : 0 < D z := by
  linarith [denom z, sq_nonneg (X z-Y z), sq_pos_of_pos (sub_pos.mpr h), sq_nonneg (Y z-1)]

theorem normalize {z c : ℂ} (hc : c ≠ 0) (h : 1 < X z) :
    traces (-(1+z)*c) c (z*c) = S z := by
  have he : 1 + z*(1+z) ≠ 0 := normSq_pos.mp (nonpole h)
  have h₂ : (-(1+z)*c)^2 + c^2 + (z*c)^2 = 2*c^2*(1+z*(1+z)) := by ring
  have h₃ : (-(1+z)*c)^3 + c^3 + (z*c)^3 = -3*c^3*(z*(1+z)) := by ring
  rw [traces, h₂, h₃, S, value]
  push_cast
  field_simp
  ring

private theorem imaginary (w : ℂ) :
    (value w).im = (27/4) * (w.im*(2*w.re+3*normSq w-(normSq w)^2)) /
      (normSq (1+w))^3 := by
  rw [value, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, map_pow]
  simp only [pow_succ, pow_zero, mul_re, mul_im, add_re, add_im,
    one_re, one_im, normSq_apply]
  ring

theorem factor (z : ℂ) :
    (S z).im = (27/4)*z.im*(X z-Y z)*(X z-1)*(Y z-1)*(X z*Y z+X z+Y z)/(D z)^3 := by
  have h₁ : (z*(1+z)).im = z.im*(Y z-X z) := by simp [X, Y, normSq_apply]; ring
  have h₂ : 2*(z*(1+z)).re = (Y z-X z)^2-X z-Y z := by simp [X,Y,normSq_apply]; ring
  rw [S, imaginary, h₁, h₂, normSq_mul]
  change 27/4 * (z.im*(Y z-X z)*((Y z-X z)^2-X z-Y z+3*(X z*Y z)-(X z*Y z)^2)) /
    (D z)^3 = _
  ring

theorem real_iff {z : ℂ} (h : 1 < X z) (hz : z.im ≠ 0) :
    (S z).im = 0 ↔ Y z = X z ∨ Y z = 1 := by
  have hX : 0 < X z := by linarith
  have hY : 0 ≤ Y z := normSq_nonneg _
  have hU : 0 < X z*Y z+X z+Y z := by positivity
  have hD := nonpole h
  rw [factor, div_eq_zero_iff]
  norm_num [hz, hU.ne', hD.ne', sub_eq_zero, h.ne']
  exact or_congr eq_comm Iff.rfl

def passage (x : ℝ) := -(27*x^2)/(4*(x-1)^3)
def era (x : ℝ) := 27*x/(4*(x-1)^3)

private theorem quad (z : ℂ) :
    z*(1+z) = (↑(Y z) - ↑(X z))*z - ↑(X z) := by
  apply Complex.ext <;> simp [X,Y,normSq_apply] <;> ring

theorem passage_value {z : ℂ} (h : 1 < X z) (hy : Y z = X z) :
    S z = ↑(passage (X z)) := by
  have hn : (X z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  rw [S, quad, hy, sub_self, zero_mul, zero_sub, value, passage]
  push_cast
  rw [show (1:ℂ) + -↑(X z) = -(↑(X z)-1) by ring]
  field_simp

theorem era_value {z : ℂ} (h : 1 < X z) (hy : Y z = 1) :
    S z = ↑(era (X z)) := by
  have hn : (X z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  have hp : 1+z ≠ 0 := normSq_pos.mp (show 0 < Y z by rw [hy]; norm_num)
  have hx := quad z
  rw [hy, ofReal_one] at hx
  have hd : 1 + z*(1+z) = -(↑(X z)-1)*(1+z) := by rw [hx]; ring
  have hq : z^2 = -↑(X z)*(1+z) := by
    linear_combination hx
  rw [S, value, hd, era, mul_pow, hq]
  push_cast
  field_simp

theorem era_range {z : ℂ} (hz : z.im ≠ 0) (hy : Y z = 1) : X z < 4 := by
  simp [Y, X, normSq_apply] at hy ⊢
  nlinarith [sq_pos_of_ne_zero hz]

theorem cut_values {x : ℝ} (h : 1 < x) (h' : x < 4) :
    passage x < 0 ∧ 1 < era x ∧ (27/2 < era x ↔ x < 2) := by
  have hd : 0 < 4*(x-1)^3 := by have := sub_pos.mpr h; positivity
  have hx : 0 < x := by linarith
  have hp : 0 < 2*x^2-2*x+1 := by nlinarith [sq_nonneg (2*x-1)]
  unfold passage era
  rw [one_lt_div hd, lt_div_iff₀ hd]
  refine ⟨div_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) hd, ?_, ?_⟩
  · linarith [mul_pos (sub_pos.mpr h') (sq_pos_of_pos (show 0 < 2*x+1 by linarith))]
  · constructor
    · intro he
      by_contra! hu
      linarith [mul_nonneg (sub_nonneg.mpr hu) hp.le]
    · intro he
      linarith [mul_pos (sub_pos.mpr he) hp]


/-- The two exterior real cuts and the bit value from squared side lengths. -/
theorem classify {z : ℂ} (hx : 1 < X z) (hz : z.im ≠ 0) :
    ((S z).im = 0 ∧ (S z).re < 0 ↔ Y z = X z) ∧
    ((S z).im = 0 ∧ 1 < (S z).re ↔ Y z = 1) ∧
    ((S z).im = 0 ∧ 27/2 < (S z).re ↔ Y z = 1 ∧ X z < 2) := by
  rw [real_iff hx hz]
  by_cases hp : Y z = X z
  · have hn : passage (X z) < 0 := by
      unfold passage
      have ht := sub_pos.mpr hx
      have h0 : 0 < X z := by linarith
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
    rw [passage_value hx hp, ofReal_re]
    simp [hp, hx.ne', hn, show ¬1 < passage (X z) by linarith,
      show ¬(27:ℝ)/2 < passage (X z) by linarith]
  by_cases he : Y z = 1
  · obtain ⟨_, h₁, h₂⟩ := cut_values hx (era_range hz he)
    rw [era_value hx he, ofReal_re]
    simp [hx.ne, he, h₁, h₂, show ¬era (X z) < 0 by linarith]
  simp [hp, he]

end
end Tidal.Cuts
