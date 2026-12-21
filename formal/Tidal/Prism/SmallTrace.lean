import Tidal.Prism.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Tides
open Optics Precision
open scoped Matrix
variable {ε : ℝ} {M N : Mat} {H β : ℝ}


theorem cubic_difference {U V : ℂ} (hβ : 0 ≤ β) (hv : ‖V‖ ≤ H^4)
    (hu : ‖U-V‖ ≤ 7*H^2*β) :
    ‖6*U^2-6*V^2‖ ≤ 42*H^2*β*(7*H^2*β+2*H^4) := by
  have ht := (norm_le_norm_sub_add U V).trans (add_le_add hu hv)
  rw [show (6:ℂ)*U^2-6*V^2 = 6*(U-V)*(U+V) by ring,norm_mul,norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6))
    ((norm_add_le _ _).trans (add_le_add ht hv)) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem small_index {H : ℝ} (hp : 0 < H)
    (hi : invariant M = ((H^2:ℝ):ℂ)) (hc : ‖Matrix.trace (M^3)‖ ≤ H^4) :
    ‖special M‖ ≤ 6*H^2 := by
  change ‖6*Matrix.trace (M^3)^2/(invariant M)^3‖ ≤ _
  rw [hi,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),Complex.norm_ofNat]
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc 2)
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring)

theorem identity {A B : Mat} (ha : invariant A ≠ 0) (hb : invariant B ≠ 0) :
    (special A - special B)*(invariant A)^3 =
      (6*Matrix.trace (A^3)^2-6*Matrix.trace (B^3)^2) -
      special B*((invariant A)^3-(invariant B)^3) := by
  have h (M : Mat) (hm : invariant M ≠ 0) :
      special M*(invariant M)^3 = 6*Matrix.trace (M^3)^2 :=
    div_mul_cancel₀ _ (pow_ne_zero _ hm)
  rw [sub_mul,h A ha,mul_sub,h B hb]
  ring

/-- Uniform up to the flat endpoint at a cost quadratic in relative noise
and linear in absolute noise. -/
theorem small_trace (hp : 0 < H) (hl : H ≤ 5) (hw : weight M = H)
    (hi : invariant M = ((H^2:ℝ):ℂ)) (hc : ‖Matrix.trace (M^3)‖ ≤ H^4)
    (hb : weight (M-N) ≤ β) (hr : 6*β ≤ H) :
    H^2/2 ≤ (invariant N).re ∧
      ‖special N-special M‖*H^2 ≤ 6000*β*(H^2+β) := by
  have hβ : 0 ≤ β := (sqrt_nonneg _).trans hb
  obtain ⟨hq,hv⟩ := variation hw hb (by linarith)
  rw [hi] at hq
  obtain ⟨h₀,h₁,_⟩ := basic hp hr hq
  refine ⟨h₀,?_⟩
  have ha : invariant N ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h₁)
  have hm : invariant M ≠ 0 := by rw [hi]; exact_mod_cast (by positivity : H^2 ≠ 0)
  have ht := norm_sub_le (6*Matrix.trace (N^3)^2-6*Matrix.trace (M^3)^2)
    (special M*((invariant N)^3-(invariant M)^3))
  rw [← identity ha hm,norm_mul,norm_pow,norm_mul,hi] at ht
  have hu := ht.trans (add_le_add (cubic_difference hβ hc hv)
    (mul_le_mul (small_index hp hi hc) (cube_gap hp hβ hr hq) (norm_nonneg _) (by positivity)))
  have hh := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3)
    (norm_nonneg _)) hu
  apply le_of_mul_le_mul_right _ (by positivity : 0 < H^4)
  linarith only [hh,mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ H^6*β),show 0 ≤ H^6*β by positivity,
    show 0 ≤ H^4*β^2 by positivity]

end
end Tidal.Prism
