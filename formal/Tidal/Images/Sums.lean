import Tidal.Spike.Prefix

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

def sum (P : ℕ → Prop) (g : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, if P i then g i else 0

theorem head (h : ∀ᶠ i in atTop, P i → |g i-c| ≤ ε) :
    ∃ K : ℝ, ∀ᶠ n in atTop,
      |sum P g n-c*Polarity.all P n| ≤ K+ε*Polarity.all P n := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  refine ⟨|sum P g k-c*Polarity.all P k|-ε*Polarity.all P k,?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  induction n, hn using Nat.le_induction with
  | base => rw [sub_add_cancel]
  | succ i hi ih =>
    unfold sum Polarity.all at *
    simp only [Finset.sum_range_succ]
    by_cases he : P i
    · rw [if_pos he,if_pos he,mul_add c,mul_one,add_sub_add_comm]
      exact (abs_add_le ..).trans (by linarith only [ih,hk i hi he])
    simpa only [if_neg he,add_zero] using! ih

theorem spread (ht : Tendsto A atTop atTop)
    (hm : Tendsto (fun i => Polarity.all P i/A i) atTop (𝓝 m))
    (hg : ∀ᶠ i in atTop, P i → |g i-c| ≤ ε)
    (hd : ε*m < d) :
    ∀ᶠ i in atTop, |sum P g i/A i-c*m| ≤ d := by
  obtain ⟨K,hK⟩ := head hg
  have hh := ((ht.const_div_atTop K).add (hm.const_mul ε)).add
    (((hm.const_mul c).sub_const (c*m)).abs)
  rw [sub_self,abs_zero,zero_add,add_zero] at hh
  filter_upwards [hK,ht.eventually (eventually_gt_atTop 0),hh.eventually_lt_const hd]
    with i hi ha hl
  refine (abs_sub_le _ (c*(Polarity.all P i/A i)) _).trans
    ((add_le_add_left ?_ _).trans hl.le)
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos ha,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hi ha.le

end
end Tidal.Images
