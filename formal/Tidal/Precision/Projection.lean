import Tidal.Precision.Strict

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

variable {M V N : Mat} {t : ℂ}

def slack (M : Mat) := √(power M ^ 2 - ‖invariant M‖^2)

theorem slack_pos (h : ‖invariant M‖ < power M) : 0 < slack M :=
  sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (neg_lt.mpr ((neg_le_self (norm_nonneg _)).trans_lt h)) h))

private theorem parameter (h : ‖invariant M‖ < power M) :
    ∃ t : ℂ, ‖t‖ < 1 ∧ invariant M = t*↑(power M + slack M) ∧
      ‖t‖^2*(power M + slack M) = power M - slack M := by
  have hp := (norm_nonneg _).trans_lt h
  have hs := slack_pos h
  have hd := add_pos hp hs
  let t := invariant M / (↑(power M + slack M):ℂ)
  refine ⟨t,?_,(div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')).symm,?_⟩
  · unfold t
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact (div_lt_one hd).mpr (h.trans (lt_add_of_pos_right _ hs))
  unfold t
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_pow]
  have hw := Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (neg_le.mpr ((neg_le_self (norm_nonneg _)).trans h.le)) h.le))
  field_simp
  unfold slack
  linear_combination hw

private theorem null (he : invariant M = t*↑(power M + slack M))
    (ht : ‖t‖^2*(power M + slack M) = power M - slack M) :
    invariant (M - t • Mᴴ) = 0 := by
  have hs : t*star t = (↑(‖t‖^2):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hw := congrArg Complex.ofReal ht
  rw [Complex.ofReal_mul,Complex.ofReal_sub] at hw
  rw [subtract_adjoint,he,Complex.star_def,map_mul,Complex.conj_ofReal]
  rw [Complex.star_def] at hs
  have hd : (↑(power M + slack M):ℂ) = ↑(power M) + ↑(slack M) := Complex.ofReal_add _ _
  linear_combination t * (↑(power M+slack M):ℂ) * hs + t * hw + t * hd

theorem project (h : ‖invariant M‖ < power M) :
    ∃ (V : Mat) (t : ℂ), (Tide M → Tide V) ∧ invariant V = 0 ∧ M-V = t • Vᴴ ∧
      ‖t‖ < 1 ∧ ‖t‖^2*(power M + slack M) = power M - slack M := by
  obtain ⟨t,hu,he,ht⟩ := parameter h
  let a : ℂ := (Complex.ofReal (1-‖t‖^2))⁻¹
  let V := a • (M - t • Mᴴ)
  refine ⟨V,t,fun p => (p.sub (p.adjoint.scale _)).scale _,?_,?_,hu,ht⟩
  · unfold V
    rw [invariant_smul,null he ht,mul_zero]
  have hp : 0 < 1-‖t‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hu (by decide))
  have ha : star a = a := by rw [Complex.star_def]; simp [a]
  have hc : t*(a*star t) = a - 1 := by
    rw [mul_left_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have hs : a * (1-(↑(‖t‖^2):ℂ)) = 1 := by
      unfold a
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),Complex.ofReal_one]
    linear_combination -hs
  unfold V
  rw [Matrix.conjTranspose_smul,ha,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose,smul_sub,smul_sub,smul_sub,smul_smul,smul_smul,
    smul_smul,smul_smul,mul_assoc t a,hc,sub_smul,one_smul,mul_comm t a]
  abel

theorem projection (p : Tide M) (h : ‖invariant M‖ < power M) :
    ∃ (V : Mat) (t : ℂ), Tide V ∧ invariant V = 0 ∧ M-V = t • Vᴴ ∧
      ‖t‖ < 1 ∧ ‖t‖^2*(power M + slack M) = power M - slack M := by
  obtain ⟨V,t,hp,hh⟩ := project h
  exact ⟨V,t,hp p,hh⟩

end
end Tidal.Precision
