import Tidal.Recover.Profile

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Collar Landing
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}

theorem harmonic (θ ν x : ℝ) (k : ℕ) :
    Control 1 k x (fun y => cos (θ+ν*y)) ((1+|ν|)^k) ∧
    Control 1 k x (fun y => sin (θ+ν*y)) ((1+|ν|)^k) := by
  have hc : ContDiffAt ℝ ∞ (fun y => cos (θ+ν*y)) x := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun y => sin (θ+ν*y)) x := by fun_prop
  induction k with
  | zero =>
    rw [pow_zero]; exact ⟨Control.low hc (abs_cos_le_one _) _,Control.low hs (abs_sin_le_one _) _⟩
  | succ k ih =>
    have ht := one_le_pow₀ (n := k+1) (le_add_of_nonneg_right (abs_nonneg ν))
    have he : |ν| *(1+|ν|)^k ≤ (1+|ν|)^(k+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    refine ⟨Control.up hc ((abs_cos_le_one _).trans ht) ?_,
      Control.up hs ((abs_sin_le_one _).trans ht) ?_⟩
    · have hh := ih.2.scale (-ν)
      rw [abs_neg] at hh
      apply (hh.mono he).cong
      filter_upwards with y; rw [Weighted.D,(angle_deriv θ ν y).cos.deriv]; ring
    · apply ((ih.1.scale ν).mono he).cong
      filter_upwards with y; rw [Weighted.D,(angle_deriv θ ν y).sin.deriv]; ring

theorem radial_bound (ht : o.a ≤ t) :
    |o.R t*cosh (o.s t)| ≤ o.R o.a+o.h o.a ∧
    |o.j t| ≤ o.h o.a ∧ |o.p t| ≤ o.h o.a := by
  have hr := o.rpos ht
  have hh := (o.j_lt ht).le.trans (o.h_le le_rfl ht)
  refine ⟨?_,hh,(o.p_lt ht).le.trans (o.h_le le_rfl ht)⟩
  rw [abs_of_pos (mul_pos hr (cosh_pos _))]
  have he : cosh (o.s t) ≤ 1+|sinh (o.s t)| := by
    rw [abs_sinh,← cosh_abs (o.s t)]
    linarith [cosh_sub_sinh |o.s t|,exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (o.s t)))]
  rw [Orbit.j,abs_mul,abs_of_pos hr] at hh
  linarith only [mul_le_mul_of_nonneg_left he hr.le,hh,o.R_le le_rfl ht]

theorem single_mode {a b : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (κ θ ν' c x : ℝ) (k : ℕ) :
    Control 1 k x (fun y => c+(a-b*cos (θ+ν'*y))/exp κ)
      (|c| + |(exp κ)⁻¹| *(A+B*(1+|ν'|)^k)) := by
  have hh := ((harmonic θ ν' x k).1.scale b).mono
    (mul_le_mul_of_nonneg_right hb (by positivity))
  apply ((Control.const c).add ((((Control.const a).mono ha).sub hh).scale (exp κ)⁻¹)).cong
  filter_upwards with y; simp only [Pi.add_apply,Pi.sub_apply]; ring

end
end Tidal.Recover
