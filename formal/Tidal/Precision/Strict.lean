import Tidal.Precision.Power

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

variable {M : Mat} {t z : ℂ}

private theorem self {v : Fin 3 → ℂ} (h : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  have he : star v ⬝ᵥ v = ↑(∑ i, Complex.normSq (v i)) := by
    simp [dotProduct,Complex.normSq_eq_conj_mul_self]
  rw [he,ne_eq,Complex.ofReal_eq_zero,Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i => Complex.normSq (v i)) (fun i _ => Complex.normSq_nonneg _)]
  exact fun H => h (funext fun i => Complex.normSq_eq_zero.mp (H i (Finset.mem_univ _)))

private theorem ray (ht : M = t • Mᴴ) (hz : Eigen M z) : z = t * star z := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at he
  apply mul_right_cancel₀ (self hv)
  calc
    _ = star v ⬝ᵥ (M *ᵥ v) := by rw [← he,dotProduct_smul,smul_eq_mul]
    _ = _ := by
      rw [ht,Matrix.smul_mulVec,dotProduct_smul,Matrix.dotProduct_mulVec,← Matrix.star_mulVec,
        ← he,star_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem Tide.skew (h : Tide M) (he : Outside (special M)) (t : ℂ) : M ≠ t • Mᴴ := by
  intro ht
  obtain ⟨A,B,hs,hr⟩ := h.form
  obtain ⟨u,v,w,p⟩ := sorted A B
  rw [hs] at he
  obtain ⟨hv,hw⟩ := p.strict he
  rw [(p.ratios hv hw).1] at he
  apply collinear _ he
  have he₁ := ray ht ((hr v).mpr (p.roots.mpr (.inr (.inl rfl))))
  have he₂ := ray ht ((hr w).mpr (p.roots.mpr (.inr (.inr rfl))))
  have hn : t ≠ 0 := fun hh => (norm_pos_iff.mp hv) (by simpa [hh] using he₁)
  have hz : w/v = star (w/v) := by
    calc
      _ = (t*star w)/(t*star v) := congrArg₂ (· / ·) he₂ he₁
      _ = _ := by rw [mul_div_mul_left _ _ hn,Complex.star_def,map_div₀]
  have := congrArg Complex.im hz
  rw [Complex.star_def,Complex.conj_im] at this
  linarith

theorem signal (he : Outside (special M)) : 0 < ‖invariant M‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact he.ne (by simp [special,show Matrix.trace (M^2) = 0 from h])

theorem Tide.strict (h : Tide M) (he : Outside (special M)) : ‖invariant M‖ < power M := by
  refine (shadow M).lt_of_ne fun hm => ?_
  let z := invariant M
  let t := z / (power M:ℂ)
  have hp := (signal he).trans_eq hm
  have hn : ‖t‖ = 1 := by
    rw [show t = invariant M/(power M:ℂ) from rfl,norm_div,hm,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  have ht : t * star (invariant M) = (power M:ℂ) := by
    rw [show t = invariant M/(power M:ℂ) from rfl,div_mul_eq_mul_div,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,hm,Complex.ofReal_pow,sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  apply h.skew he t
  apply sub_eq_zero.mp
  apply vanishes
  rw [power_sub,power_smul,hn,power_adjoint,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    ← sq,← invariant,Precision.adjoint,ht,Complex.ofReal_re]
  ring

theorem Tide.range (h : Tide M) (he : Outside (special M)) : contrast M ∈ Ioo 0 1 := by
  have hp := (signal he).trans (h.strict he)
  exact ⟨div_pos (signal he) hp,(div_lt_one hp).mpr (h.strict he)⟩

end
end Tidal.Precision
