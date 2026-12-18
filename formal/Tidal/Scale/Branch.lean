import Tidal.Scale.Order
import Tidal.Scale.Supply

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y u v A σ l ε : ℝ} {E H : Set ℝ} {f : ℝ → ℝ} {n j : ℕ}

theorem head (hu : u ∈ Ioo (0:ℝ) 1) (hj : 1 ≤ j) (he : gaussMap^[n] x = gaussInv j u) :
    digit x n = j ∧ gaussMap^[n+1] x = u := by
  rw [digit,Function.iterate_succ_apply',he,gaussMap_gaussInv_nat hu hj,gaussInv,
    one_div_one_div,Nat.floor_eq_iff (by have := hu.1; positivity)]
  exact ⟨⟨by linarith [hu.1],by linarith [hu.2]⟩,rfl⟩

theorem common_prefix (hy : Point y)
    (hv : v ∈ Ioo (0:ℝ) 1) (he : y = branch x n v) :
    Agree n x y ∧ gaussMap^[n] y = v := by
  refine ⟨same_word.mpr (hy.eq_word (w := word x n) ⟨v,hv,he.symm⟩).symm,?_⟩
  have ha := cancel_word (word x n).val (word x n).property.2 hv
  rw [(word x n).property.1] at ha
  rw [he]
  exact ha

theorem distance (hx : Point x) (hu : gaussMap^[n] x = u) (hv : v ∈ Ioo (0:ℝ) 1)
    (he : y = branch x n v) :
    |x-y| * (D x n u * D x n v) = |u-v| := by
  subst u
  have hp := (hx.iter n).1.1
  have h := congrArg abs (prefix_difference x n hp.le hv.1.le)
  rw [show branch x n (gaussMap^[n] x) = x from hx.prefix n,← he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_div,
    abs_of_pos (mul_pos (D_pos _ _ hp.le) (D_pos _ _ hv.1.le)),abs_sub_comm y,
    abs_sub_comm v] at h
  exact (eq_div_iff (mul_pos (D_pos _ _ hp.le) (D_pos _ _ hv.1.le)).ne').mp h

theorem supply_gap (h : Supply A σ l E H f) (he : ε ∈ H) (hp : 0 < ε) :
    Separation (f l) (f (l+ε)) ε := by
  simpa only [add_sub_cancel_left,abs_of_pos hp] using
    h.chart.separation h.base (h.allowed _ he) (by linarith : l ≠ l+ε)

theorem strong_gap (h : Supply A σ l E H f) (he : ε ∈ H) (hp : 0 < ε)
    (ht : error A ≤ 1/32) : 93/32 * ε ≤ |f l-f (l+ε)| := by
  have hb := h.chart.absolute h.base (h.allowed _ he)
  rw [add_sub_cancel_left,abs_of_pos hp] at hb
  have hs := supply_gap h he hp
  have hv := (coord_bounds (Ioo_subset_Icc_self hs.right.1) (Ioo_subset_Icc_self hs.left.1)).1
  rw [abs_sub_comm (f l)]
  linarith only [hv,(abs_le.mp hb).1,mul_le_mul_of_nonneg_right ht hp.le]

theorem split_eq (hx : Point x) (hy : Point y) (ha : Agree n x y)
    (hd : digit x n ≠ digit y n) : splitAt x y = n :=
  first_eq (P := fun i => digit x i ≠ digit y i)
    ⟨hd,fun _ hi => not_not.mpr (Streak.matching hx hy ha hi)⟩

theorem coarse (hx : Point x) (hu : gaussMap^[n] x = u) (hv : v ∈ Ioo (0:ℝ) 1)
    (he : y = branch x n v) :
    |x-y| * Q x n ^ 2 ≤ |u-v| ∧ |u-v| ≤ 4 * (|x-y| * Q x n ^ 2) := by
  rw [← distance hx hu hv he]
  have h₁ : u ∈ Ioo (0:ℝ) 1 := hu ▸ (hx.iter n).1
  have hd {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : Q x n ≤ D x n z ∧ D x n z ≤ 2 * Q x n := by
    refine ⟨?_,(D_le _ _ hz.2.le).trans (denom_one _ _).2.2⟩
    exact le_add_of_nonneg_right (mul_nonneg (gaussDenoms_bounds ..).2.1 hz.1.le)
  rw [show 4 * (|x-y| * Q x n ^ 2) = |x-y| * (2*Q x n * (2*Q x n)) by ring,pow_two]
  exact ⟨mul_le_mul_of_nonneg_left
    (mul_le_mul (hd h₁).1 (hd hv).1 (Q_pos ..).le (D_pos _ _ h₁.1.le).le) (abs_nonneg _),
    mul_le_mul_of_nonneg_left
    (mul_le_mul (hd h₁).2 (hd hv).2 (D_pos _ _ hv.1.le).le (by have := Q_pos x n; positivity))
      (abs_nonneg _)⟩

end
end Tidal.Scale
