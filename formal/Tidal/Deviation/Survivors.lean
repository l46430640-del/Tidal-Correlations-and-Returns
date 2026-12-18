import Tidal.Deviation.Trial

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

namespace Trial

/-- Only count windows entirely inside the retained list. -/
def starts (u : Trial) (k : ℕ) := u.s.card - (k-1)
def total (u : Trial) (k : ℕ) (W : Window) :=
  listSum W u.p (indices u.N u.s) (indices u.N u.t) (u.starts k)

theorem full (k : ℕ) : ∀ᶠ u in reliable, 0 < u.starts k :=
  many.eventually (eventually_gt_atTop (k-1)) |>.mono fun _ h => Nat.sub_pos_of_lt h

theorem starts_ratio (k : ℕ) :
    Tendsto (fun u : Trial => (u.starts k:ℝ)/u.s.card) reliable (𝓝 1) := by
  have ht : Tendsto (fun u : Trial => (u.s.card:ℝ)) reliable atTop :=
    tendsto_natCast_atTop_atTop.comp many
  have h := (ht.const_div_atTop ((k-1:ℕ):ℝ)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [many.eventually (eventually_gt_atTop (k-1))] with u hu
  have hp : 0 < u.s.card := lt_of_le_of_lt (Nat.zero_le _) hu
  rw [starts,Nat.cast_sub hu.le,sub_div,div_self (by positivity : (u.s.card:ℝ) ≠ 0)]

variable {k : ℕ} {W : Window}

theorem boundary (h : Local W k) (u : Trial) :
    |u.total k W - matched (atPair W) u.p u.N u.s u.t| ≤ k + 4*k*u.holes := by
  refine (abs_sub_le _ (listSum W u.p (indices u.N u.s) (indices u.N u.t) u.s.card) _).trans
    (add_le_add ?_ (h.loss u.left u.right u.equi u.p))
  let G := onList W u.p (indices u.N u.s) (indices u.N u.t)
  have hm : u.starts k ≤ u.s.card := Nat.sub_le ..
  unfold total listSum
  rw [← Finset.sum_range_add_sum_Ico G hm,sub_add_cancel_left,abs_neg]
  calc
    _ ≤ ∑ i ∈ Finset.Ico (u.starts k) u.s.card, |G i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ Finset.Ico (u.starts k) u.s.card, (1:ℝ) :=
      Finset.sum_le_sum fun _ _ => h.bound _
    _ ≤ k := by
      simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
      norm_cast
      unfold starts
      omega

theorem average (h : Local W k) (he : Test (atPair W)) :
    Tendsto (fun u : Trial => u.total k W/u.starts k) reliable (𝓝 0) := by
  have ht : Tendsto (fun u : Trial => (u.s.card:ℝ)) reliable atTop :=
    tendsto_natCast_atTop_atTop.comp many
  have hd := (ht.const_div_atTop (k:ℝ)).add (lost_ratio.const_mul (4*(k:ℝ)))
  rw [mul_zero,add_zero] at hd
  have hl : Tendsto (fun u : Trial =>
      (u.total k W-matched (atPair W) u.p u.N u.s u.t)/u.s.card) reliable (𝓝 0) := by
    refine squeeze_zero_norm (fun u => ?_) hd
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show (0:ℝ) ≤ u.s.card by positivity),
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (boundary h u) (by positivity)
  have h₁ := (hl.add (deviation he)).div (starts_ratio k) one_ne_zero
  rw [zero_add,zero_div] at h₁
  refine h₁.congr' ?_
  filter_upwards [many.eventually (eventually_gt_atTop 0)] with u hu
  dsimp only [Pi.div_apply]
  rw [← add_div,sub_add_cancel,div_div_div_cancel_right₀ (by positivity : (u.s.card:ℝ) ≠ 0)]

end Trial

end
end Tidal.Deviation
