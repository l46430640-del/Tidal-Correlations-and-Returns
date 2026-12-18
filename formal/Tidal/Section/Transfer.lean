import Tidal.Section.Reading

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! Control of an additive error in the original phase gives
control of logarithmic secants. Cross-multiplication avoids
differentiating the shadow or extending it across a gap. -/

variable {x y a b P E ε d σ : ℝ}

theorem log_diff (hp : 0 < P) (hx : 1 ≤ P*x) (hy : 1 ≤ P*y) :
    |log x - log y| ≤ P*|x-y| := by
  have pos {u : ℝ} (h : 1 ≤ P*u) : 0 < u :=
    pos_of_mul_pos_right (one_pos.trans_le h) hp.le
  have bound (u v : ℝ) (hu : 1 ≤ P*u) (hv : 1 ≤ P*v) :
      log u - log v ≤ P*|u-v| := by
    rw [← log_div (pos hu).ne' (pos hv).ne']
    refine (log_le_sub_one_of_pos (div_pos (pos hu) (pos hv))).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ (pos hv)]
    linarith only [le_abs_self (u-v),mul_le_mul_of_nonneg_right hv (abs_nonneg (u-v))]
  exact abs_sub_le_iff.mpr ⟨bound _ _ hx hy,by rw [abs_sub_comm]; exact bound _ _ hy hx⟩

theorem ratio (hp : 0 < P) (hx : 1 ≤ P*x) (hy : 1 ≤ P*y)
    (ha : 1 ≤ P*a) (hb : 1 ≤ P*b) (hu : b ≤ 1) (he : 0 ≤ E)
    (hf : |a-b| ≤ |d|) (hg : |y-b| ≤ E) (hc : |(x-a)-(y-b)| ≤ E*|d|) :
    |(log x - log y)-(log a - log b)| ≤ 2*P^2*E*|d| := by
  have pos {u : ℝ} (h : 1 ≤ P*u) : 0 < u :=
    pos_of_mul_pos_right (one_pos.trans_le h) hp.le
  have prod {u v : ℝ} (h : 1 ≤ P*u) (k : 1 ≤ P*v) : 1 ≤ P^2*(u*v) := by
    rw [sq,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le h k
  have hc' : |x*b-y*a| ≤ 2*E*|d| := by
    rw [show x*b-y*a = b*((x-a)-(y-b))+(b-a)*(y-b) by ring]
    have hh := abs_add_le (b*((x-a)-(y-b))) ((b-a)*(y-b))
    rw [abs_mul,abs_mul,abs_of_pos (pos hb),abs_sub_comm b a] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hc (pos hb).le,
      mul_le_mul_of_nonneg_right hu (mul_nonneg he (abs_nonneg d)),
      mul_le_mul hf hg (abs_nonneg _) (abs_nonneg d)]
  have h := (log_diff (sq_pos_of_pos hp) (prod hx hb) (prod hy ha)).trans
    (mul_le_mul_of_nonneg_left hc' (sq_nonneg _))
  rw [log_mul (pos hx).ne' (pos hb).ne',log_mul (pos hy).ne' (pos ha).ne'] at h
  convert! h using 1
  · congr 1; ring
  · ring

theorem invert (hs : σ = 1 ∨ σ = -1) (hp : 0 < P)
    (hx : 1 ≤ P*x) (hy : 1 ≤ P*y) (he : ε ≤ 1/2)
    (hm : |log x-log y+σ*d| ≤ ε*|d|) : |d| ≤ 2*P*|x-y| := by
  have h := abs_sub_le (log x-log y+σ*d) 0 (log x-log y)
  rw [add_sub_cancel_left,abs_mul,show |σ|=1 by rcases hs with rfl|rfl <;> norm_num,
    one_mul,sub_zero,zero_sub,abs_neg] at h
  linarith only [h,hm,log_diff hp hx hy,mul_le_mul_of_nonneg_right he (abs_nonneg d)]

end
end Tidal.Section
