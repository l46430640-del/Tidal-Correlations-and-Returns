import Tidal.Assembly.Slope

open Set Real
namespace Tidal.Letter.Assembly
noncomputable section

variable {δ d C σ ρ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w R : ℕ}

open Spelling (peak rate_pos)

private theorem log_upper : log (69/50) ≤ 0.35*Spelling.rate := by
  have h := log_div_le_sum_range_add (x := 19/119) (by norm_num) (by norm_num) 3
  rw [show (1+(19:ℝ)/119)/(1-19/119) = 69/50 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h,Alternation.digits.1]

theorem sufficient_count (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ k : ℕ, 6/5*peak k ≤ ρ ∧ (k:ℝ) ≤ log (1/ρ)/Spelling.rate+1.35 := by
  have hp := hρ.1
  have hn := log_nonneg (show 1 ≤ 1/ρ by rw [le_div_iff₀ hp]; linarith [hρ.2])
  let t := log (1/ρ)/Spelling.rate
  let k := ⌈t+0.35⌉₊
  have ht : 0 ≤ t := div_nonneg hn rate_pos.le
  have he : log (1/ρ) ≤ ((k:ℝ)-0.35)*Spelling.rate :=
    (div_le_iff₀ rate_pos).mp (le_sub_iff_add_le.mpr (Nat.le_ceil (t+0.35)))
  rw [log_div one_ne_zero hp.ne',log_one] at he
  refine ⟨k,le_trans (b := 69/50*exp (-Spelling.rate*k)) ?_ ?_,?_⟩
  · linarith only [(Alternation.calibrated k).2]
  · rw [← log_le_log_iff (by positivity) hp,log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith only [log_upper,he]
  change (k:ℝ) ≤ t+1.35
  have hu : (k:ℝ) < t+0.35+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [hu]

/-- Locate the first lower bound which can meet the tolerance. -/
theorem crossing (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ k : ℕ, 249/500*peak k ≤ ρ ∧ ∀ i < k, ρ < 249/500*peak i := by
  obtain ⟨k,hk,_⟩ := sufficient_count hρ
  have he : ∃ j : ℕ, 249/500*peak j ≤ ρ :=
    ⟨k,by linarith only [hk,Spelling.peak_pos k]⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hi => lt_of_not_ge (Nat.find_min he hi)⟩

private theorem log_lower {k : ℕ} (hp : 0 < ρ) (hk : 249/500*peak k ≤ ρ) :
    log (1/ρ)/Spelling.rate ≤ k+0.755 := by
  have hl : -0.755*Spelling.rate ≤ log (249/500) := by
    rw [show (249:ℝ)/500 = 1/(2*(250/249)) by norm_num,one_div,log_inv,
      log_mul (by norm_num) (by norm_num)]
    linarith only [Alternation.digits.1,log_two_lt_d9,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 250/249)]
  have he := log_le_log (by positivity)
    ((mul_le_mul_of_nonneg_left (Alternation.calibrated k).1 (by norm_num)).trans hk)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he
  rw [div_le_iff₀ rate_pos,log_div one_ne_zero hp.ne',log_one]
  linarith only [he,hl]

theorem lower_charge {z : ℝ} (hρ : ρ ∈ Ioo (0:ℝ) (1/2))
    (ha : 2*(w:ℝ)+2 ≤ z)
    (hb : ∀ s : ℕ, ρ < 249/500*peak s → 2*((w:ℝ)+s+1) ≤ z) :
    max 2 (2*(log (1/ρ)/Spelling.rate)-1.51) ≤ z-2*w := by
  refine max_le (by linarith only [ha]) ?_
  obtain ⟨k,hk,hi⟩ := crossing hρ
  have hu := log_lower hρ.1 hk
  cases k with
  | zero => rw [Nat.cast_zero] at hu; linarith only [hu,ha]
  | succ i => rw [Nat.cast_succ] at hu; linarith only [hu,hb i (hi i (Nat.lt_succ_self i))]

/-- Uniform in warning and reliability. The cost of one more digit
of reliability is set by the exponent of the most probable words. -/
theorem Slope.uniform (h : N.Slope) (hR : 1 < R)
    (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) :
    N.cost R w ρ-2*w ∈ Icc (max 2 (2*(log (1/ρ)/Spelling.rate)-1.51))
      (2*(log (1/ρ)/Spelling.rate)+2.7) := by
  obtain ⟨k,hk,hu⟩ := sufficient_count hρ
  obtain ⟨ha,hb⟩ := ((h R hR ρ hρ).1 k hk w).2
  exact ⟨lower_charge hρ ha (fun s hs => (h R hR ρ hρ).2.1 s hs w),by linarith only [hu,hb]⟩

theorem Slope.estimate (h : N.Slope) (hR : 1 < R)
    (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) :
    |N.cost R w ρ-2*w-2*log (1/ρ)/Spelling.rate| ≤ 2.7 := by
  obtain ⟨hl,hu⟩ := h.uniform (w := w) hR hρ
  rw [abs_le,mul_div_assoc]
  constructor <;> linarith only [(max_le_iff.mp hl).2,hu]

end
end Tidal.Letter.Assembly
