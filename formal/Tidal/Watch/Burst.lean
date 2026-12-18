import Tidal.Watch.Protection

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {S : Set ℝ} {b c r : ℝ}

theorem Regular.lower (hr : Regular S) (hc : c < h) (E : ℝ) :
    ∃ L : ℕ, ∀ x ∈ S, ∀ i : ℕ, L ≤ i →
      c*(i+1)+E*log (size i) ≤ time x i := by
  by_contra! hn
  choose x hx i hi he using hn
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have ha := (hr.limit (.of_forall hx) ht).sub ((log_size_zero.comp ht).const_mul E)
  rw [mul_zero,sub_zero] at ha
  have hb := ha.mul ((tendsto_natCast_div_add_atTop (1:ℝ)).comp ht)
  rw [mul_one] at hb
  obtain ⟨k,hk,hq⟩ := ((ht.eventually (eventually_gt_atTop 0)).and
    (hb.eventually_const_lt hc)).exists
  simp only [Function.comp_apply,← mul_div_assoc,← sub_div] at hq
  rw [div_mul_cancel₀ _ (by positivity : (i k:ℝ) ≠ 0),lt_div_iff₀ (by positivity)] at hq
  linarith only [he k,hq]

theorem Regular.coarse (hr : Regular S) :
    ∃ K > 0, ∀ x ∈ S, ∀ a n : ℕ, ∀ y : ℝ,
      |y-gaussMap^[a] x| ≤ exp (-(K*(n+log (size a)))) →
      Horizon.Matches (gaussMap^[a] x) y n := by
  obtain ⟨C,hC,hc⟩ := hr.increment
  obtain ⟨D,hD,hd⟩ := hr.guard
  refine ⟨C+D,by positivity,fun x hx a n y hy => ?_⟩
  have hs : log (size (a+n)) ≤ n+log (size a) := by
    rw [log_le_iff_le_exp (size_pos _),exp_add,exp_log (size_pos a)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp n) (size_pos _).le)
    unfold size
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have he := hc x hx a n
  have hg := hd x hx a (a+n) (Nat.le_add_right ..) y (hy.trans (exp_le_exp.mpr (by
    unfold time
    linarith only [he,mul_le_mul_of_nonneg_left hs hD.le])))
  rwa [Nat.add_sub_cancel_left] at hg

theorem Regular.burst (hr : Regular S) (hb : 0 < b) (hbr : b < r) (hc : 0 < c) :
    ∃ L : ℕ, ∀ x ∈ S, ∀ i : ℕ, L ≤ i → ∀ y : ℝ,
      |y-gaussMap^[i] x| ≤ exp (-(c*exp (r*i))) →
      Horizon.Matches (gaussMap^[i] x) y ⌊exp (b*i)⌋₊ := by
  obtain ⟨K,hK,he⟩ := hr.coarse
  have ht := tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hbr))
  obtain ⟨L,hL⟩ := eventually_atTop.mp (((eventually_gt_atTop (0:ℕ)).and
    (log_size_zero.eventually_le_const hb)).and (ht.eventually (eventually_ge_atTop (2*K/c))))
  refine ⟨L,fun x hx i hi y hy => he x hx _ _ _ (hy.trans (exp_le_exp.mpr (neg_le_neg ?_)))⟩
  obtain ⟨⟨hp,hl⟩,hu⟩ := hL i hi
  rw [div_le_iff₀ (by positivity : 0 < (i:ℝ))] at hl
  have hl' : log (size i) ≤ exp (b*i) :=
    hl.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  rw [Function.comp_apply,div_le_iff₀ hc] at hu
  have hg := mul_le_mul_of_nonneg_right hu (exp_pos (b*i)).le
  rw [mul_comm (exp _),mul_assoc c,← exp_add,sub_mul,sub_add_cancel] at hg
  have hh := add_le_add (Nat.floor_le (exp_pos (b*i)).le) hl'
  exact (mul_le_mul_of_nonneg_left hh hK.le).trans (by linarith only [hg])

end
end Tidal.Watch
