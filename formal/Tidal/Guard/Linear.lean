import Tidal.Guard.Traces

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

def cubic (M : Mat) := Matrix.trace (M^3)

variable {M N : Mat}

/-! Remove the component parallel to the adjoint. In the difference
of the two relative trace variations those components cancel. -/

def remainder (M N : Mat) : Mat :=
  N - (Matrix.trace (M*N)/(power M:ℂ)) • Mᴴ

theorem projected (hp : 0 < power M) (N : Mat) :
    power (remainder M N) = power N - ‖Matrix.trace (M*N)‖^2/power M := by
  let a := Matrix.trace (M*N)
  have he : Matrix.trace (Nᴴ*Mᴴ) = star a := by
    rw [← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose]
  rw [remainder,power_sub,power_smul,power_adjoint,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow]
  change power N + ‖a‖^2 / power M^2 * power M -
    2 * ((a/(power M:ℂ))*star a).re = power N - ‖a‖^2 / power M
  rw [div_mul_eq_mul_div a,Complex.star_def,Complex.mul_conj,← Complex.ofReal_div,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  field_simp
  ring

def fraction (M : Mat) := √(1-contrast M^2)

theorem sensitivity (hp : 0 < power M) :
    weight (remainder M M) = fraction M * weight M := by
  apply (sq_eq_sq₀ (show 0 ≤ weight (remainder M M) from Real.sqrt_nonneg _)
    (show 0 ≤ fraction M * weight M from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  have hc : contrast M ≤ 1 := (div_le_one hp).mpr (shadow _)
  have hh : 0 ≤ contrast M := div_nonneg (norm_nonneg _) hp.le
  rw [square,projected hp,mul_pow,fraction,Real.sq_sqrt (by nlinarith),square,contrast,
    Precision.invariant,← sq]
  field_simp

theorem joint (hp : 0 < power M) (hb : weight (M^2)*‖invariant M‖ ≤ 2*weight M*‖cubic M‖)
    (E : Mat) :
    ‖Matrix.trace (M^2*E)*invariant M-Matrix.trace (M*E)*cubic M‖ ≤
      (2+fraction M)*(weight M*weight E)*‖cubic M‖ := by
  have h₁ : weight (remainder M (M^2)) ≤ weight (M^2) :=
    Real.sqrt_le_sqrt (by rw [projected hp]; exact sub_le_self _ (by positivity))
  have he : Matrix.trace (M^2*E)*invariant M-Matrix.trace (M*E)*cubic M =
      Matrix.trace (remainder M (M^2)*E)*invariant M -
        Matrix.trace (remainder M M*E)*cubic M := by
    simp only [remainder,Matrix.smul_mul,sub_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
      ← pow_succ',← sq,Precision.invariant,cubic]
    ring
  rw [he]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul]
  have hy : 0 ≤ weight E := Real.sqrt_nonneg _
  have h₀ := (pairing (remainder M (M^2)) E).trans (mul_le_mul_of_nonneg_right h₁ hy)
  have h₂ := pairing (remainder M M) E
  rw [sensitivity hp] at h₂
  linarith only [mul_le_mul_of_nonneg_right h₀ (norm_nonneg (invariant M)),
    mul_le_mul_of_nonneg_right h₂ (norm_nonneg (cubic M)),mul_le_mul_of_nonneg_right hb hy]

theorem ratio {M E : Mat} {t : ℝ} (ht : 0 ≤ t) (hp : 0 < power M)
    (hq : invariant M ≠ 0) (hf : cubic M ≠ 0)
    (hb : weight (M^2)*‖invariant M‖ ≤ 2*weight M*‖cubic M‖)
    (he : (2+fraction M)*(weight M*weight E) ≤ 3/20*t*‖invariant M‖)
    (h₂ : weight E^2 ≤ t/1000*‖invariant M‖)
    (h₃ : 3*weight M*weight E^2+weight E^3 ≤ t/1000*‖cubic M‖) :
    ‖2*((cubic (M-E)-cubic M)/cubic M)-3*((invariant (M-E)-invariant M)/invariant M)‖ ≤
      19/20*t := by
  let l := (Matrix.trace (M^2*E)*invariant M-Matrix.trace (M*E)*cubic M)/(cubic M*invariant M)
  let g := (cubic (M-E)-cubic M+3*Matrix.trace (M^2*E))/cubic M
  let j := invariant E/invariant M
  have hl : ‖l‖ ≤ 3/20*t := by
    unfold l
    rw [norm_div,norm_mul,div_le_iff₀ (by positivity)]
    exact (joint hp hb E).trans ((mul_le_mul_of_nonneg_right he
      (norm_nonneg _)).trans_eq (by ring))
  have hg : ‖g‖ ≤ t/1000 := by
    unfold g
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hf)]
    exact (cubic_residual M E).trans h₃
  have hj : ‖j‖ ≤ t/1000 := by
    unfold j
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hq)]
    rw [square] at h₂
    exact (shadow E).trans h₂
  have hc : 2*((cubic (M-E)-cubic M)/cubic M)-3*((invariant (M-E)-invariant M)/invariant M) =
      2*g-3*j-6*l := by
    unfold g j l
    rw [invariant_sub]
    field_simp
    ring
  rw [hc]
  refine ((norm_sub_le ..).trans (add_le_add_left (norm_sub_le ..) _)).trans ?_
  simp only [norm_mul,Complex.norm_ofNat]
  linarith

end
end Tidal.Guard
