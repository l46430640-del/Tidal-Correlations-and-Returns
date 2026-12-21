import Tidal.Tangent.Error

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

variable {P : ℝ → Mat}

theorem pointwise (h : Ray M V t) (hf : Critical.third V = 0) (hs : 0 < s)
    (hr : 1-s ∈ Ico (0:ℝ) 1) (hd : weight (M-N) ≤ (1-s)*clearance M)
    (hn : weight (N-V) ≤ 1) :
    |impact M N s-leading V (part V) N s| ≤ s^2*‖special M‖+
      budget M V t*(‖Critical.third N‖+‖principal (part V) (N-V)‖) := by
  calc
    _ ≤ |impact M N s-s^2*‖special N‖|+
        |s^2*‖special N‖-leading V (part V) N s| := abs_sub_le ..
    _ ≤ _ := by
      apply add_le_add _ (reduce h hf hs hr hd hn)
      rw [impact,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg s)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
      exact (abs_norm_sub_norm_le ..).trans (by rw [sub_right_comm,sub_self,zero_sub,norm_neg])

theorem negligible (h : Ray M V t) (hf : Critical.third V = 0)
    (hp : Tendsto P (𝓝[>] 0) (𝓝 V))
    (hd : ∀ᶠ s in 𝓝[>] (0:ℝ), weight (M-P s) ≤ (1-s)*clearance M) :
    Tendsto (fun s => impact M (P s) s-leading V (part V) (P s) s) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Continuous Critical.third := (continuous_id.pow 3).matrix_trace
  have hg : Continuous (principal (part V)) := by
    unfold principal
    exact continuous_const.mul ((continuous_const.mul continuous_id).matrix_trace)
  have hu := ((hz.pow 2).mul_const ‖special M‖).add
    ((((hc.tendsto V).comp hp).norm.add
      (((hg.tendsto (V-V)).comp (hp.sub_const V)).norm)).const_mul (budget M V t))
  have hw := (hp.sub_const V).norm
  have h₀ : principal (part V) 0 = 0 := by simp [principal]
  simp only [hf,sub_self,h₀,norm_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero] at hu hw
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [Critical.small,hd,hw.eventually (gt_mem_nhds zero_lt_one)] with s hs he hv
  rw [Real.norm_eq_abs]
  exact pointwise h hf hs.1 hs.2 he (by rw [Precision.frobenius];exact hv.le)

end
end Tidal.Tangent
