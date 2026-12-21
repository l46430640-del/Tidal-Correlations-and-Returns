import Tidal.Aperture.Angles

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

def phase (w θ : ℝ) : ℂ := ⟨tilt w θ,spin w θ⟩

theorem distance (w θ : ℝ) :
    dist (phase w θ) 1 = √(2*(1-tilt w θ)) := by
  rw [dist_eq_norm]
  nth_rw 1 [← Real.sqrt_sq (norm_nonneg (phase w θ-1))]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,phase]
  linear_combination angle_unit w θ

theorem lower (w θ : ℝ) :
    1-cos θ ≤ 2*exp (-w)*cone w θ := by
  rw [cone,Real.sinh_eq,Real.cosh_eq,exp_neg]
  field_simp
  linarith only [neg_one_le_cos θ]

theorem endpoint (hθ : cos θ ≠ 1) :
    Tendsto (fun w => phase w θ) atTop (𝓝 1) := by
  have hp := sub_pos.mpr ((cos_le_one θ).lt_of_ne hθ)
  have ht : Tendsto (fun w => 2*exp (-w)*exp (-w)*(1+cos θ)/(1-cos θ)) atTop (𝓝 0) := by
    simpa using! (((tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul
      tendsto_exp_neg_atTop_nhds_zero).mul_const (1+cos θ)).div_const (1-cos θ)
  have hl : Tendsto (fun w => 1-tilt w θ) atTop (𝓝 0) := by
    refine squeeze_zero (fun w => sub_nonneg.mpr ((le_abs_self _).trans (tilt_le ..)))
      (fun w => ?_) ht
    apply (le_div_iff₀ hp).mpr
    apply (mul_le_mul_of_nonneg_left (lower w θ)
      (sub_nonneg.mpr ((le_abs_self _).trans (tilt_le ..)))).trans
    have he : (1-tilt w θ)*cone w θ = exp (-w)*(1+cos θ) := by
      rw [sub_mul,one_mul,tilt,div_mul_cancel₀ _ (cone_pos ..).ne',cone,← cosh_sub_sinh]
      ring
    exact le_of_eq (by linear_combination 2*exp (-w)*he)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [distance]
  simpa only [mul_zero,sqrt_zero] using (hl.const_mul 2).sqrt

end
end Tidal.Aperture
