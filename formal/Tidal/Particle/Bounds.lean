import Tidal.Particle.Hamilton

open Set Filter Topology Real
namespace Tidal.Particle
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Momentum estimates uniform even at the poles. No division
by sin x or an angular exclusion is necessary. -/

open Sky

def weight (a : Mark) (b : Sky) := |a.k|+(|a.c|+2*|b.H|+|b.P|)*|a.m|
def cost (a : Mark) (b : Sky) :=
  √b.φ*(b.R+b.C+|a.m| *|b.J|+|a.m| *|b.P|)

namespace Sky
variable {b : Sky} (a : Mark) (x ρ : ℝ)

theorem C_pos (h : b.good) : 0 < b.C := mul_pos h.1 (cosh_pos _)

theorem L_le (a : Mark) (b : Sky) (x : ℝ) : |b.L a x| ≤ weight a b := by
  have hQ : |b.Q a x| ≤ |a.c|+2*|b.H|+|b.P| := by
    apply (abs_sub _ _).trans
    apply add_le_add
    · simpa using abs_add_le a.c (2*b.H)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hQ (abs_nonneg _))

theorem angular (b : Sky) (x : ℝ) :
    (b.J*sin x)^2 = 2*b.C*b.F x - b.F x^2 - b.R^2 := by
  rw [F_eq]
  linear_combination b.J^2*sin_sq_add_cos_sq x - b.C_eq

theorem mass_bounds (h : b.good) :
    √(b.φ*(b.R*b.F x)) ≤ b.W a x ρ ∧
    √b.φ*|a.m*b.F x| ≤ b.W a x ρ ∧ √b.φ*|b.L a x| ≤ b.W a x ρ := by
  have hf := F_pos x h
  have hr := h.1
  have hp := h.2
  have h1 := sq_nonneg (a.m*b.F x)
  have h2 := sq_nonneg (b.L a x)
  have he := W_sq a x ρ h
  unfold mass at he
  have hw := W_pos a x ρ h
  refine ⟨?_,?_,?_⟩
  · rw [sqrt_le_iff]
    exact ⟨hw.le,by nlinarith [sq_nonneg ρ,mul_nonneg hp.le h1,mul_nonneg hp.le h2]⟩
  all_goals
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hw.le
    rw [mul_pow,sq_abs,sq_sqrt hp.le]
    linarith only [he,sq_nonneg ρ,mul_nonneg hp.le h1,mul_nonneg hp.le h2,
      mul_nonneg hp.le (mul_pos hr hf).le]

theorem polar_bound (h : b.good) : b.R/2*|b.J*sin x| ≤ (b.R+b.C)*√(b.R*b.F x) := by
  have hr := h.1
  have hf := F_pos x h
  have hc := C_pos h
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,sq_abs,angular,sq_sqrt (by positivity)]
  have he : b.R*b.C/2 ≤ (b.R+b.C)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos hr hf).le,
    sq_nonneg (b.R*b.F x),sq_nonneg (b.R^2)]

theorem force_le (h : b.good) : |b.force a x ρ| ≤ cost a b := by
  obtain ⟨h1,h2,h3⟩ := mass_bounds a x ρ h
  have hr := h.1
  have hp := h.2
  have hc := C_pos h
  have hs := abs_sin_le_one x
  have hh := sqrt_pos.mpr hp
  have hw := W_pos a x ρ h
  rw [force,abs_div,abs_neg,abs_of_pos hw,div_le_iff₀ hw,slope,abs_mul,abs_of_pos hp]
  have ha : √b.φ*(b.R/2*|b.J*sin x|) ≤ (b.R+b.C)*b.W a x ρ := by
    refine (mul_le_mul_of_nonneg_left (polar_bound x h) hh.le).trans ?_
    rw [mul_left_comm,← sqrt_mul hp.le]
    gcongr
  have hb : √b.φ*|a.m^2*b.F x*b.J*sin x| ≤ |a.m| *|b.J| *b.W a x ρ := by
    rw [show a.m^2*b.F x*b.J*sin x = (a.m*b.F x)*(a.m*b.J)*sin x by ring,
      abs_mul,abs_mul,abs_mul a.m b.J,← mul_assoc,← mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ |a.m| *|b.J| by positivity),
      mul_le_of_le_one_right (show 0 ≤ √b.φ*|a.m*b.F x| *(|a.m| *|b.J|) by positivity) hs]
  have hd : √b.φ*|b.L a x*a.m*b.P*sin x| ≤ |a.m| *|b.P| *b.W a x ρ := by
    rw [abs_mul,abs_mul,abs_mul,← mul_assoc,← mul_assoc,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ |a.m| *|b.P| by positivity),
      mul_le_of_le_one_right (show 0 ≤ √b.φ*|b.L a x| *|a.m| *|b.P| by positivity) hs]
  have he : √b.φ*|(b.R/2+a.m^2*b.F x)*b.J*sin x-b.L a x*a.m*b.P*sin x| ≤
      (b.R+b.C+|a.m| *|b.J|+|a.m| *|b.P|)*b.W a x ρ := by
    rw [add_mul,add_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hh.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add_left (abs_add_le _ _) _) hh.le).trans ?_
    rw [mul_assoc (b.R/2),abs_mul (b.R/2),abs_of_pos (by positivity : 0 < b.R/2)]
    linarith only [ha,hb,hd]
  unfold cost
  have hx := mul_le_mul_of_nonneg_left he hh.le
  rw [← mul_assoc,← sq,sq_sqrt hp.le] at hx
  linarith only [hx]

end Sky

def envelope (a : Mark) (b : Sky) := b.R+b.R*cost a b+weight a b*b.φ

theorem speed_bound {b : Sky} (h : b.good) (a : Mark) (p : Plane) :
    ‖b.drive a p‖ ≤ envelope a b := by
  have hr := h.1
  have hp := h.2
  have h1 := b.speed_lt a h p
  have h2 := b.force_le a (p 0) (p 1) h
  have h3 := L_le a b (p 0)
  have hw := (abs_nonneg _).trans h3
  have hc := (abs_nonneg _).trans h2
  unfold envelope
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact h1.le.trans (by linarith only [mul_nonneg hr.le hc,mul_nonneg hw hp.le])
  · change |b.R*b.force a (p 0) (p 1)-b.L a (p 0)*b.φ| ≤ _
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hr,abs_mul,abs_of_pos hp]
    linarith only [hr,mul_le_mul_of_nonneg_left h2 hr.le,mul_le_mul_of_nonneg_right h3 hp.le]

end
end Tidal.Particle
