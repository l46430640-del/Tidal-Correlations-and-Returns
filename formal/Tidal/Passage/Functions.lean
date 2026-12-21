import Tidal.Passage.Slice

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

def mag (x : ℝ) := (4*x^2-1)/3
def mix (x : ℝ) := 2*(x-1/x)/3
def magnetic (q : ℝ) := (q^2+1+(1/q)^2)/3
def scalar (q : ℝ) := (q-1/q)^2/(3*(q+1/q))

theorem magnetic_eq (a : Train) (i : ℕ) : magnetic (Q a i) = mag (ratio a i) := by
  have hp := zero_lt_one.trans (high a i)
  have hs := sum a i
  rw [mag,magnetic,show ratio a i = (Q a i+1/Q a i)/2 by linarith]
  field_simp
  ring

theorem scalar_eq (a : Train) (i : ℕ) : scalar (Q a i) = mix (ratio a i) := by
  have hp := zero_lt_one.trans (high a i)
  have hs := sum a i
  rw [mix,scalar,show ratio a i = (Q a i+1/Q a i)/2 by linarith]
  field_simp
  ring

theorem mag_diff (x y : ℝ) : |mag x-mag y| = 4/3 * |x-y| * |x+y| := by
  rw [show mag x-mag y = 4/3*(x-y)*(x+y) by unfold mag; ring,abs_mul,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4/3)]

theorem mix_diff (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |mix x-mix y| ≤ 4/3 * |x-y| := by
  have h₁ := zero_lt_one.trans_le hx
  have h₂ := zero_lt_one.trans_le hy
  rw [show mix x-mix y = 2/3*(1+1/(x*y))*(x-y) by unfold mix; field_simp; ring,
    abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)/3*(1+1/(x*y)))]
  gcongr
  linarith only [one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hx hy)]

theorem mixed_error (hx : 1 ≤ x) (hc : 1/2 ≤ c) (hd : |c-1| ≤ 3*d)
    (hw : |w-mag x| ≤ 4*d*x^2) : |(w-1)/(2*x*c)-mix x| ≤ 8*d*x := by
  have hp := zero_lt_one.trans_le hx
  have hc' : 0 < c := by linarith
  have ht : 0 ≤ d := by linarith only [hd,abs_nonneg (c-1)]
  have hm : 0 ≤ mag x-1 := by unfold mag; nlinarith
  have hf : 2*x*mix x = mag x-1 := by unfold mix mag; field_simp; ring
  rw [div_sub' (by positivity : 2*x*c ≠ 0),abs_div,abs_of_pos (by positivity : 0 < 2*x*c),
    div_le_iff₀ (by positivity)]
  rw [show w-1-2*x*c*mix x = w-mag x-(c-1)*(mag x-1) by linear_combination -c*hf]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hm]
  have hh := mul_le_mul hd (show mag x-1 ≤ 4/3*x^2 by unfold mag; linarith) hm (by positivity)
  linarith only [hw,hh,mul_le_mul_of_nonneg_right hc (show 0 ≤ d*x^2 by positivity)]

end
end Tidal.Passage
