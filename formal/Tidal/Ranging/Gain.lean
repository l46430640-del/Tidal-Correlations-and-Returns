import Tidal.Ranging.Extremes

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

open Spectral Letter.Tilt

theorem conditioning {σ : ℂ} (hs : σ ≠ 0) :
    |spread σ-√(27/(4*‖σ‖))| ≤ 3 := by
  let d := 27/(4*σ)
  obtain ⟨u,v,w,hg⟩ := sorted d d
  have he : spread σ = ‖w‖/‖v‖ := by
    refine (span_eq (P := Root d d) one_ne_zero (hg.lower.trans hg.upper)
      (fun t => by simp only [one_mul]; exact hg.roots)).trans ?_
    rw [max_eq_right hg.upper,min_eq_right hg.lower]
  have h₀ : d ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs)
  have hd : ‖d‖ = 27/(4*‖σ‖) := by
    unfold d
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
  rw [he,← hd]
  obtain ⟨h₁,h₂⟩ := leading h₀ hg
  exact (abs_sub_le _ ‖w‖ _).trans (by linarith only [h₁,h₂])

theorem sharp :
    Tendsto (fun σ : ℂ => √‖σ‖*spread σ) (𝓝[≠] 0) (𝓝 (√(27/4))) := by
  have ht : Tendsto (fun σ : ℂ => 3*√‖σ‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! ((continuous_const.mul (continuous_norm.sqrt)) :
      Continuous fun σ : ℂ => 3*√‖σ‖).continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hs : σ ≠ 0 := hσ
  have hn := norm_pos_iff.mpr hs
  have hh : √‖σ‖*√(27/(4*‖σ‖)) = √(27/4) := by
    rw [← sqrt_mul hn.le]
    congr 1
    field_simp
  rw [Real.norm_eq_abs,← hh,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm 3]
  exact mul_le_mul_of_nonneg_left (conditioning hs) (sqrt_nonneg _)

end
end Tidal.Ranging
