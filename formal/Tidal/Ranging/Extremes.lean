import Tidal.Plateau.Spread

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

open Spectral
variable {D m l r : ℝ} {b c z : ℂ}

theorem least (hl : 0 < l) (hm : l ≤ m) (hr : 0 < r) (hp : D = m*l*r)
    (he : |D*l-D| ≤ l^3) : |r/l-r| ≤ 1 := by
  have hm' := hl.trans_le hm
  have hd : 0 < D := by rw [hp]; positivity
  rw [show D*l-D = D*(l-1) by ring,abs_mul,abs_of_pos hd] at he
  rw [show r/l-r = -(r*(l-1))/l by field_simp; ring,abs_div,abs_neg,abs_mul,
    abs_of_pos hr,abs_of_pos hl,div_le_iff₀ hl,one_mul]
  apply le_of_mul_le_mul_left _ (mul_pos hm' hl)
  rw [hp] at he
  linarith only [he,mul_le_mul_of_nonneg_right hm (sq_nonneg l)]

theorem greatest (hd : 0 < D) (hr : 0 < r) (hi : D ≤ 3*r^2)
    (he : |r^3-D*r| ≤ D) : |r-√D| ≤ 2 := by
  have hk : √D ≤ 2*r := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have hh : r^3-D*r = (r-√D)*(r+√D)*r := by
    linear_combination r*(sq_sqrt hd.le)
  rw [hh,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos (by positivity : 0 < r+√D)] at he
  apply le_of_mul_le_mul_right _ hr
  apply le_of_mul_le_mul_right _ (show 0 < r+√D by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hk (sqrt_nonneg D),sq_sqrt hd.le,sq_nonneg r]

theorem lower_error (h : Root c c z) : |‖c‖*‖z‖-‖c‖| ≤ ‖z‖^3 := by
  have hh : c*z-(-c) = z^3 := by unfold Root at h; linear_combination -h
  have hu := abs_norm_sub_norm_le (c*z) (-c)
  rw [hh,norm_pow,norm_mul,norm_neg] at hu
  exact hu

theorem upper_error (h : Root c c z) : |‖z‖^3-‖c‖*‖z‖| ≤ ‖c‖ := by
  have hh : z^3-c*z = c := sub_eq_zero.mp h
  have hu := abs_norm_sub_norm_le (z^3) (c*z)
  rw [hh,norm_pow,norm_mul] at hu
  exact hu

theorem leading {u v w : ℂ} (hc : c ≠ 0) (h : Sorted c c u v w) :
    |‖w‖/‖v‖-‖w‖| ≤ 1 ∧ |‖w‖-√‖c‖| ≤ 2 := by
  have hv := norm_pos_iff.mpr (show v ≠ 0 from fun he => hc (by rw [← h.prod,he];ring))
  have hw := hv.trans_le (h.lower.trans h.upper)
  have he : ‖c‖ = ‖u‖*‖v‖*‖w‖ := by rw [← h.prod,norm_mul,norm_mul]
  have hi : Spectral.radius c c ≤ ‖w‖ := by
    unfold Spectral.radius
    rcases h.roots.mp (biggest_root c c) with hh|hh|hh <;> rw [hh]
    · exact h.upper
    · exact h.lower.trans h.upper
  exact ⟨least hv h.lower hw he (lower_error h.toSplit.mid),
    greatest (norm_pos_iff.mpr hc) hw ((sum_bound c c).trans (by gcongr; exact nonneg c c))
      (upper_error h.toSplit.right)⟩

end
end Tidal.Ranging
