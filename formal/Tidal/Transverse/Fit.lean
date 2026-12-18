import Tidal.Transverse.Meeting

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! Two-point arithmetic. Track the small factor E separately from
powers of the subexponential cost M. The exponent is inferred by
composition and is uniform in the length of the orbit. -/

structure Fit (M δ : ℝ) (k : ℕ) (E x y : ℝ) : Prop where
  big : 10 ≤ M
  dist : 0 ≤ δ
  scale : 0 ≤ E
  left : |x| ≤ M^k*E
  right : |y| ≤ M^k*E
  diff : |x-y| ≤ M^k*E*δ

namespace Fit

variable {M δ E F x y z w : ℝ} {k j : ℕ}

theorem base (h : Fit M δ k E x y) : 1 ≤ M := by linarith [h.big]

theorem pos (h : Fit M δ k E x y) : 0 < M := by linarith [h.big]

theorem up (h : Fit M δ k E x y) (hj : k ≤ j) : Fit M δ j E x y := by
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.base hj) h.scale
  exact ⟨h.big,h.dist,h.scale,h.left.trans hu,h.right.trans hu,
    h.diff.trans (mul_le_mul_of_nonneg_right hu h.dist)⟩

theorem const (hm : 10 ≤ M) (hd : 0 ≤ δ) (hx : |x| ≤ 10) : Fit M δ 1 1 x x := by
  have hy : |x| ≤ M^1*1 := by simpa using hx.trans hm
  exact ⟨hm,hd,zero_le_one,hy,hy,by rw [sub_self,abs_zero]; positivity⟩

theorem flip (h : Fit M δ k E x y) : Fit M δ k E y x :=
  ⟨h.big,h.dist,h.scale,h.right,h.left,by rw [abs_sub_comm]; exact h.diff⟩

theorem neg (h : Fit M δ k E x y) : Fit M δ k E (-x) (-y) :=
  ⟨h.big,h.dist,h.scale,by simpa using h.left,by simpa using h.right,
    by rw [neg_sub_neg,abs_sub_comm]; exact h.diff⟩

theorem add (h : Fit M δ k E x y) (g : Fit M δ j E z w) : Fit M δ (k+j+1) E (x+z) (y+w) := by
  have hh : M^k*E + M^j*E ≤ M^(k+j+1)*E := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ h.scale
    rw [pow_succ]
    linarith only [pow_le_pow_right₀ h.base (show k ≤ k+j by omega),
      pow_le_pow_right₀ h.base (show j ≤ k+j by omega),
      mul_le_mul_of_nonneg_left (show 2 ≤ M by linarith [h.big]) (pow_nonneg h.pos.le (k+j))]
  refine ⟨h.big,h.dist,h.scale,(abs_add_le ..).trans ((add_le_add h.left g.left).trans hh),
    (abs_add_le ..).trans ((add_le_add h.right g.right).trans hh),?_⟩
  rw [add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add h.diff g.diff).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hh h.dist

theorem sub (h : Fit M δ k E x y) (g : Fit M δ j E z w) : Fit M δ (k+j+1) E (x-z) (y-w) :=
  h.add g.neg

theorem mul (h : Fit M δ k E x y) (g : Fit M δ j F z w) :
    Fit M δ (k+j+1) (E*F) (x*z) (y*w) := by
  have hp := h.pos
  have hd := h.dist
  have he := h.scale
  have hf := g.scale
  have hh : 2*(M^k*E*(M^j*F)) ≤ M^(k+j+1)*(E*F) := by
    rw [pow_succ,pow_add]
    linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ M by linarith [h.big])
      (by positivity : 0 ≤ M^k*E*(M^j*F))]
  have hu : M^k*E*(M^j*F) ≤ M^(k+j+1)*(E*F) := by
    linarith only [hh,show 0 ≤ M^k*E*(M^j*F) by positivity]
  refine ⟨h.big,h.dist,by positivity,?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) (by positivity)).trans hu
  · rw [abs_mul]
    exact (mul_le_mul h.right g.right (abs_nonneg _) (by positivity)).trans hu
  rw [show x*z-y*w = (x-y)*z+y*(z-w) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right hh hd,
    mul_le_mul h.diff g.left (abs_nonneg _) (by positivity),
    mul_le_mul h.right g.diff (abs_nonneg _) (by positivity)]

theorem times (h : Fit M δ k E x y) (g : Fit M δ j 1 z w) :
    Fit M δ (k+j+1) E (x*z) (y*w) := by simpa only [mul_one] using h.mul g

theorem scaleBy (h : Fit M δ k 1 x y) (g : Fit M δ j E z w) :
    Fit M δ (k+j+1) E (x*z) (y*w) := by simpa only [one_mul] using h.mul g

theorem sq (h : Fit M δ k 1 x y) : Fit M δ (k+k+1) 1 (x^2) (y^2) := by
  simpa only [pow_two] using h.times h

theorem inv (h : Fit M δ k 1 x y) (hx : 1 ≤ M^j*x) (hy : 1 ≤ M^j*y) :
    Fit M δ (k+j+j) 1 x⁻¹ y⁻¹ := by
  have hp := h.pos
  have hx' : 0 < x := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hx) (by positivity)
  have hy' : 0 < y := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hy) (by positivity)
  have hx'' : |x⁻¹| ≤ M^j := by rwa [abs_of_pos (by positivity), inv_le_iff_one_le_mul₀' hx',mul_comm]
  have hy'' : |y⁻¹| ≤ M^j := by rwa [abs_of_pos (by positivity), inv_le_iff_one_le_mul₀' hy',mul_comm]
  have hh : M^j ≤ M^(k+j+j)*1 := by
    rw [mul_one]
    exact pow_le_pow_right₀ h.base (by omega)
  refine ⟨h.big,h.dist,zero_le_one,hx''.trans hh,hy''.trans hh,?_⟩
  rw [show x⁻¹-y⁻¹ = (y-x)*x⁻¹*y⁻¹ by field_simp,abs_mul,abs_mul,
    abs_sub_comm y x,pow_add,pow_add]
  have hd := h.dist
  linarith only [mul_le_mul (mul_le_mul h.diff hx'' (abs_nonneg _) (by positivity))
    hy'' (abs_nonneg _) (by positivity)]

theorem div {l : ℕ} (h : Fit M δ k E x y) (g : Fit M δ j 1 z w)
    (hz : 1 ≤ M^l*z) (hw : 1 ≤ M^l*w) : Fit M δ (k+(j+l+l)+1) E (x/z) (y/w) := by
  simpa only [div_eq_mul_inv] using h.times (g.inv hz hw)

theorem unit (hm : 10 ≤ M) (hd : 0 ≤ δ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hf : |x-y| ≤ M^k*δ) : Fit M δ k 1 x y := by
  have he : 1 ≤ M^k*1 := by rw [mul_one]; exact one_le_pow₀ (by linarith)
  exact ⟨hm,hd,zero_le_one,hx.trans he,hy.trans he,by rwa [mul_one]⟩

end Fit

end
end Tidal.Transverse
