import Tidal.Guard.Division

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

variable {M N : Mat} {t : ℝ}

theorem transfer (ht : 0 ≤ t) (hu : t ≤ 1/100) (hp : invariant M ≠ 0)
    (hf : Matrix.trace (M^3) ≠ 0)
    (h₁ : ‖invariant N - invariant M‖ ≤ (t/5)*‖invariant M‖)
    (h₂ : ‖2*((Matrix.trace (N^3) - Matrix.trace (M^3))/Matrix.trace (M^3)) -
      3*((invariant N - invariant M)/invariant M)‖ ≤ 19/20*t) :
    invariant N ≠ 0 ∧ ‖special N - special M‖ ≤ t*‖special M‖ := by
  obtain ⟨hy,h⟩ := division
    (x := (Matrix.trace (N^3) - Matrix.trace (M^3))/Matrix.trace (M^3))
    (y := (invariant N - invariant M)/invariant M) ht hu
    (by rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr hp)]) h₂
  have hh (x y : ℂ) (hy : y ≠ 0) : 1+(x-y)/y=x/y := by field_simp; ring
  rw [hh _ _ hp] at hy
  rw [hh _ _ hp,hh _ _ hf] at h
  have hn : invariant N ≠ 0 := fun hn => hy (by rw [hn,zero_div])
  have he : special N - special M =
      ((Matrix.trace (N^3) / Matrix.trace (M^3))^2 / (invariant N / invariant M)^3 - 1) *
      special M := by
    unfold special
    unfold invariant at *
    field_simp
  rw [he,norm_mul]
  exact ⟨hn,mul_le_mul_of_nonneg_right h (norm_nonneg _)⟩

end
end Tidal.Guard
