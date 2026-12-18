import Tidal.Precision.Blowup
import Tidal.Precision.Distance
import Tidal.Precision.Errors

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

variable {M N : Mat} {r : ℝ}

/-- The exact critical radius uses admissible, nonsingular *reports*:
arbitrarily high excursions occur within every strictly larger ball. -/
theorem Tide.excursions (h : Tide M) (he : Outside (special M)) (hr : radius M < r) (B : ℝ) :
    ∃ N : Mat, Tide N ∧ weight (M-N) < r * weight M ∧ invariant N ≠ 0 ∧ B < ‖special N‖ := by
  obtain ⟨V,hv,h0,hd,_⟩ := h.nearest he
  have hp : 0 < weight M := Real.sqrt_pos.mpr ((signal he).trans (h.strict he))
  exact blowup h (norm_pos_iff.mp (signal he)) hv h0
    (hd.trans_lt (mul_lt_mul_of_pos_right hr hp)) B

theorem Tide.buffer (h : Tide M) (he : Outside (special M))
    (hn : weight (M-N) ≤ r * weight M) :
    (radius M ^ 2 - r^2) * power M ≤ ‖invariant N‖ := by
  obtain ⟨V,t,_,h0,ht,hu,hd⟩ := projection h (h.strict he)
  have hp := (signal he).trans (h.strict he)
  have hb := (mul_nonneg (sub_nonneg.mpr hu.le) (pos _)).trans (gap h0 ht N)
  rw [distance h0 ht hd] at hb
  have ha := pow_le_pow_left₀ (show 0 ≤ weight (M-N) from Real.sqrt_nonneg _) hn 2
  rw [mul_pow,square,square] at ha
  rw [sub_mul,radius_sq hp,← div_div,div_mul_cancel₀ _ hp.ne']
  linarith [mul_le_of_le_one_left (norm_nonneg (invariant N)) hu.le]

open scoped Matrix.Norms.Frobenius

theorem Tide.bounded (h : Tide M) (he : Outside (special M)) (hr : 0 ≤ r) (hs : r < radius M)
    (hn : weight (M-N) ≤ r * weight M) :
    invariant N ≠ 0 ∧ ‖special N‖ ≤ 6*(1+r)^6/(radius M ^ 2 - r^2)^3 := by
  have hp := (signal he).trans (h.strict he)
  have hq := sub_pos.mpr (pow_lt_pow_left₀ hs hr (by decide : 2 ≠ 0))
  have hb := h.buffer he hn
  have hm := (mul_pos hq hp).trans_le hb
  have hw : weight N ≤ (1+r)*weight M := by
    rw [frobenius,frobenius,add_mul,one_mul]
    rw [frobenius,frobenius] at hn
    exact (norm_le_norm_add_norm_sub M N).trans (add_le_add le_rfl hn)
  refine ⟨norm_pos_iff.mp hm,?_⟩
  rw [special,norm_div,norm_mul,norm_pow,norm_pow,show ‖(6:ℂ)‖ = 6 by norm_num]
  have hc := (cubic_bound N).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 3)
  calc
    _ ≤ 6*(((1+r)*weight M)^3)^2/((radius M ^ 2-r^2)*power M)^3 := by
      change 6*‖Matrix.trace (N^3)‖^2/‖invariant N‖^3 ≤ _
      gcongr
    _ = _ := by
      rw [← square M]
      have hf : 0 < weight M := Real.sqrt_pos.mpr hp
      field_simp

end
end Tidal.Precision
