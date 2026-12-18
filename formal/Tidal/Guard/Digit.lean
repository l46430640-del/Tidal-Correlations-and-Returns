import Tidal.Guard.Leeway

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

def Balanced (M : Mat) :=
  power (M^2) * ‖invariant M‖^2 ≤ 4 * power M * ‖cubic M‖^2

def Accept (M N : Mat) (t : ℝ) :=
  weight (M-N) ≤ (t/10)*radius M*weight M

variable {M N : Mat} {t : ℝ}

/-- One guard digit past the critical radius. The reported matrix N
may even have spurious trace and antisymmetric parts. -/
theorem digit (h : Balanced M) (hs : 1 ≤ ‖special M‖)
    (ht : 0 ≤ t) (hu : t ≤ 1/100) (he : Accept M N t) :
    invariant N ≠ 0 ∧ ‖special N - special M‖ ≤ t*‖special M‖ := by
  have hp : 0 < ‖invariant M‖ := by
    apply norm_pos_iff.mpr
    intro hf
    norm_num [special, show Matrix.trace (M^2) = 0 from hf] at hs
  have hw := hp.trans_le (shadow M)
  have hx : 0 < weight M := Real.sqrt_pos.mpr hw
  have hf : ‖invariant M‖^3 ≤ 6*‖cubic M‖^2 := by
    change 1 ≤ ‖6*cubic M^2/invariant M^3‖ at hs
    rwa [norm_div,norm_pow,norm_mul,norm_pow,Complex.norm_ofNat,le_div_iff₀
      (by positivity),one_mul] at hs
  have hf' : cubic M ≠ 0 := by
    intro hh
    rw [hh,norm_zero] at hf
    linarith [pow_pos hp 3]
  have hb : weight (M^2)*‖invariant M‖ ≤ 2*weight M*‖cubic M‖ := by
    apply (sq_le_sq₀ (mul_nonneg (show 0 ≤ weight (M^2) from Real.sqrt_nonneg _) hp.le)
      (mul_nonneg (by positivity) (norm_nonneg _))).mp
    rw [mul_pow,square,mul_pow,mul_pow,square,show (2:ℝ)^2 = 4 by norm_num]
    exact h
  have h₁ : (2+fraction M)*(weight M*weight (M-N)) ≤ 3/20*t*‖invariant M‖ := by
    have hh : fraction M ≤ 1 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith [sq_nonneg (contrast M)]⟩
    refine budget ht (show 0 ≤ fraction M by exact Real.sqrt_nonneg _) hh (norm_nonneg _) ?_
    refine (mul_le_mul_of_nonneg_left he hx.le).trans_eq ?_
    rw [formula hw,fraction]
    unfold contrast
    rw [← square]
    field_simp
  obtain ⟨h₂,h₃,h₄⟩ := leeway ht hu hx (show 0 ≤ weight (M-N) from Real.sqrt_nonneg _) hp.le (norm_nonneg _)
    (by rw [square]; exact shadow _) hf (Real.sqrt_nonneg _) h₁
  refine transfer ht hu (norm_pos_iff.mp hp) hf' ?_ ?_
  · rw [square] at h₂
    simpa only [sub_sub_cancel] using (quadratic_error M (M-N)).trans h₂
  simpa only [sub_sub_cancel,cubic] using ratio ht hw (norm_pos_iff.mp hp) hf' hb h₁ h₃ h₄

end
end Tidal.Guard
