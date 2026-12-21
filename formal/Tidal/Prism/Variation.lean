import Tidal.Prism.Intensity
import Tidal.Precision.Errors

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Tides
open Optics Precision
open scoped Matrix
variable {ε : ℝ} {M N : Mat} {H β : ℝ}

theorem variation (hM : weight M = H) (hb : weight (M-N) ≤ β) (hh : β ≤ H) :
    ‖invariant N-invariant M‖ ≤ 3*H*β ∧
    ‖Matrix.trace (N^3)-Matrix.trace (M^3)‖ ≤ 7*H^2*β := by
  have hw : 0 ≤ weight (M-N) := sqrt_nonneg _
  have he : 0 ≤ β := hw.trans hb
  have hp : 0 ≤ H := he.trans hh
  have h₂ : weight (M^2) ≤ H^2 := by rw [sq,sq,← hM]; exact product ..
  have hq := quadratic_error M (M-N)
  have hc := cubic_error M (M-N)
  rw [sub_sub_cancel,hM,← square] at hq
  rw [sub_sub_cancel,hM] at hc
  constructor
  · refine hq.trans ?_
    calc
      _ ≤ 2*H*β+β^2 := by gcongr
      _ ≤ _ := by nlinarith
  refine hc.trans ?_
  calc
    _ ≤ 3*H^2*β+3*H*β^2+β^3 := by gcongr
    _ = 3*H^2*β+3*H*β*β+β^2*β := by ring
    _ ≤ 3*H^2*β+3*H*H*β+H^2*β := by gcongr
    _ = _ := by ring

theorem weight_error (h : ∀ i j, ‖N i j-M i j‖ ≤ ε) : weight (M-N) ≤ 3*ε := by
  have hp := (norm_nonneg _).trans (h 0 0)
  rw [weight,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ε^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [Complex.normSq_eq_norm_sq,Matrix.sub_apply,norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = _ := by simp; ring

theorem basic {I : ℂ} (hp : 0 < H) (hr : 6*β ≤ H)
    (hq : ‖I-(H^2:ℝ)‖ ≤ 3*H*β) :
    H^2/2 ≤ I.re ∧ H^2/2 ≤ ‖I‖ ∧ ‖I‖ ≤ 2*H^2 := by
  have hl := (Complex.abs_re_le_norm _).trans hq
  rw [Complex.sub_re,Complex.ofReal_re] at hl
  have he : H^2/2 ≤ I.re := by nlinarith [(abs_le.mp hl).1]
  refine ⟨he,he.trans (Complex.re_le_norm _),?_⟩
  have hu := norm_le_norm_sub_add I ((H^2:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hu
  nlinarith

theorem cube_gap {I : ℂ} (hp : 0 < H) (hβ : 0 ≤ β) (hr : 6*β ≤ H)
    (hq : ‖I-(H^2:ℝ)‖ ≤ 3*H*β) :
    ‖I^3-((H^2:ℝ):ℂ)^3‖ ≤ 21*H^5*β := by
  have hu := (basic hp hr hq).2.2
  let J : ℂ := (H^2:ℝ)
  have hj : ‖J‖ = H^2 := by
    unfold J
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖I^3-J^3‖ ≤ _
  rw [show I^3-J^3 = (I-J)*(I^2+I*J+J^2) by ring,norm_mul]
  refine (mul_le_mul hq ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    (norm_nonneg _) (by positivity : 0 ≤ 3*H*β)).trans ?_
  rw [norm_pow,norm_mul,norm_pow,hj]
  calc
    _ ≤ 3*H*β*((2*H^2)^2+(2*H^2)*H^2+(H^2)^2) := by gcongr
    _ = _ := by ring

end
end Tidal.Prism
