import Tidal.Timing.Slices

open Set Filter Topology Real
namespace Tidal.Timing
noncomputable section
open BianchiIX MeasureTheory Turn Shadow Selection Entropy Watch
open scoped ENNReal Classical

/-! Inverting a clock only needs two inequalities bracketing the
first passage of a level. In particular it does not need curvature
monotonicity or any continuity of the truncation index. -/

open Crossover

structure Stop (K x s : ℝ) (n : ℕ) : Prop where
  past : time x n - K*log (size n) ≤ s
  future : s ≤ time x (n+1) + K*log (size (n+1))

variable {K x s : ℝ} {a : Train} {j : ℕ → ℕ} {n : ℕ} {F : ℕ → ℝ}

theorem Close.stop (hf : Close K x F) (h1 : F n ≤ s) (h2 : s ≤ F (n+1)) : Stop K x s n := by
  exact ⟨by linarith only [(abs_le.mp (hf n)).1,h1],
    by linarith only [(abs_le.mp (hf (n+1))).2,h2]⟩

variable {ι : Type*} {l : Filter ι} {Z A : ι → ℝ} {N : ι → ℕ} {S : Set ℝ}

theorem late (hr : Watch.Regular S) (hz : ∀ᶠ i in l, Z i ∈ S) (hk : 0 ≤ K)
    (hs : Tendsto A l atTop) (he : ∀ᶠ i in l, Stop K (Z i) (A i) (N i)) :
    Tendsto N l atTop := by
  obtain ⟨M,hm,hc⟩ := hr.increment
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hz,he,hs.eventually (eventually_gt_atTop ((M+K)*size (b+1)))]
    with i hi h1 h2
  by_contra! h
  have hx := time_bound hm (hc _ hi) (N i+1)
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (size_pos (N i+1))) hk
  have ht := mul_le_mul_of_nonneg_left (show size (N i+1) ≤ size (b+1) by unfold size; gcongr)
    (add_nonneg hm hk)
  linarith only [ht,hk,h1.future,h2,hx,hl]

theorem limit (hr : Watch.Regular S) (hz : ∀ᶠ i in l, Z i ∈ S) (hn : Tendsto N l atTop)
    (he : ∀ᶠ i in l, |A i-time (Z i) (N i)| ≤ K*log (size (N i))) :
    Tendsto (fun i => A i/N i) l (𝓝 h) := by
  have ht := hr.limit hz hn
  have ha := (log_size_zero.comp hn).const_mul K
  have h1 := ht.sub ha
  have h2 := ht.add ha
  rw [mul_zero,sub_zero] at h1
  rw [mul_zero,add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [he] with i hi
    rw [Function.comp_apply,← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hi).1]) (Nat.cast_nonneg _)
  filter_upwards [he] with i hi
  rw [Function.comp_apply,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hi).2]) (Nat.cast_nonneg _)

theorem proportion (hr : Watch.Regular S) (hz : ∀ᶠ i in l, Z i ∈ S) (hk : 0 ≤ K)
    (hs : Tendsto A l atTop) (he : ∀ᶠ i in l, Stop K (Z i) (A i) (N i)) :
    Tendsto (fun i => (N i:ℝ)/A i) l (𝓝 (1/h)) := by
  have hn := late hr hz hk hs he
  have hm := (tendsto_add_atTop_nat 1).comp hn
  have ht := (hr.limit hz hn).sub ((log_size_zero.comp hn).const_mul K)
  have hu := (hr.limit hz hm).add ((log_size_zero.comp hm).const_mul K)
  have hv := hu.mul (((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (1:ℝ)).const_add 1)
  rw [mul_zero,sub_zero] at ht
  rw [mul_zero,add_zero,add_zero,mul_one] at hv
  suffices hb : Tendsto (fun i => A i/N i) l (𝓝 h) by
    simpa only [one_div,inv_div] using hb.inv₀ hpos.ne'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hv
  · filter_upwards [he] with i hi
    rw [Function.comp_apply,← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right hi.past (Nat.cast_nonneg _)
  filter_upwards [he,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  have h0 : (N i:ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc,← add_div,one_add_div h0,← Nat.cast_one (R := ℝ),
    ← Nat.cast_add,div_mul_div_cancel₀ (by positivity)]
  exact div_le_div_of_nonneg_right hi.future (Nat.cast_nonneg _)

theorem extra (hs : Tendsto A l atTop) (hn : Tendsto (fun i => (N i:ℝ)/A i) l (𝓝 (1/h))) :
    Tendsto (fun i => ((N i+1:ℕ):ℝ)/A i) l (𝓝 (1/h)) := by
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using hn.add (hs.const_div_atTop 1)

end
end Tidal.Timing
