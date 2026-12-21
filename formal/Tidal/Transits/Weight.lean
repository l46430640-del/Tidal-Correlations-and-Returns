import Tidal.Passage.Moving

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage

/-- A positive exponential sum in the angular displacement. -/
def weight (H p x : ℝ) :=
  (2*H-p)*exp (2*x)+4*H+(2*H+p)*exp (2*(-x))

variable {H p : ℝ}

theorem form (H p x : ℝ) :
    weight H p x = 4*cosh x^2*gate H p (tanh x) := by
  rw [weight,gate,tanh_eq_sinh_div_cosh,mul_sub,mul_comm p,
    show 4*cosh x^2*(sinh x/cosh x*p) = 4*cosh x*sinh x*p by
      have := cosh_pos x
      field_simp]
  rw [cosh_eq,sinh_eq,two_mul x,two_mul (-x),exp_add,exp_add]
  linear_combination -4*H*((exp_add x (-x)).symm.trans (by rw [add_neg_cancel,exp_zero]))

theorem positive (h : |p| < H) (x : ℝ) : 0 < weight H p x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have : 0 < 2*H-p := by linarith
  have : 0 < 2*H+p := by linarith
  have : 0 < H := by linarith
  unfold weight
  positivity

theorem weight_le (h : |p| < H) (hxy : |x-y| ≤ d) :
    weight H p x ≤ exp (2*d)*weight H p y := by
  have hd := (abs_nonneg _).trans hxy
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  obtain ⟨h₁,h₂⟩ := abs_le.mp hxy
  have he : 1 ≤ exp (2*d) := one_le_exp_iff.mpr (by positivity)
  rw [weight,weight,mul_add,mul_add,mul_left_comm (exp (2*d)) (2*H-p),
    mul_left_comm (exp (2*d)) (2*H+p),← exp_add,← exp_add]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by linarith))
    (le_mul_of_one_le_left (by linarith) he))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by linarith))

theorem expose (ht : o.a ≤ t) (h : sin θ ≠ 0) :
    action o θ t = 4*o.e t/weight (o.h t) (o.p t) (Taub.ξ (o.s t) θ) := by
  obtain ⟨_,hh,hz⟩ := Taub.shifted h (o.s t)
  have hp := cosh_pos (Taub.ξ (o.s t) θ)
  have hg := gain_pos ht θ
  rw [action,← sq_abs,hz,form,← hh]
  change _ = 4*o.e t/(4*cosh _^2*gain o θ t)
  field_simp

theorem compare (ht : o.a ≤ t) (hx : sin x ≠ 0) (hy : sin y ≠ 0)
    (he : |Taub.offset x - Taub.offset y| ≤ d) :
    action o x t ≤ exp (2*d)*action o y t := by
  have hh := o.p_lt ht
  have hv : 0 ≤ 4*o.e t := by unfold Orbit.e; positivity
  rw [expose ht hx,expose ht hy,← mul_div_assoc,
    div_le_div_iff₀ (positive hh _) (positive hh _),mul_comm (exp _),mul_assoc (4*o.e t)]
  apply mul_le_mul_of_nonneg_left _ hv
  apply weight_le hh
  rwa [Taub.ξ,Taub.ξ,add_sub_add_left_eq_sub,abs_sub_comm]

end
end Tidal.Transits
