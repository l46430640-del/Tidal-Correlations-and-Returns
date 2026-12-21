import Tidal.Timing.Inverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Timing Shadow
open scoped Classical
variable {C x K M t θ z : ℝ} {J : ℕ → ℕ} {i k : ℕ}

open BianchiIX Entropy Crossover Watch
variable {S : Set ℝ} {ε D y : ℝ} {n : ℕ}
theorem two (i : ℕ) : log 2 ≤ log (size i) := log_le_log two_pos (size_le i)

theorem monotone (x : ℝ) : Monotone (time x) := by
  intro i n h
  exact mul_le_mul_of_nonneg_left (log_le_log (Q_pos x i) (Q_mono x h)) two_pos.le

theorem extended (hr : Watch.Regular S) (he : 0 < ε) :
    ∃ D ≥ 0, ∀ x ∈ S, ∀ i n : ℕ,
      |time x (i+n)-time x i-h*n| ≤ ε*n+D*log (size i) := by
  obtain ⟨M,hm,hM⟩ := hr.increment
  obtain ⟨B,hb,hB⟩ := hr.blocks ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  let L := B+N/log 2
  have hl := log_two_pos
  have ht := hpos
  have hp : 0 ≤ L := by unfold L; positivity
  refine ⟨2+M*(L+1)+h*L,by positivity,fun x hx i n => ?_⟩
  have hv := hr.point x hx
  have ha := log_size_pos i
  have hf := mul_nonneg hm (show 0 ≤ (L+1)*log (size i) by positivity)
  have hg := mul_nonneg ht.le (show 0 ≤ L*log (size i) by positivity)
  have hd : sum x (i+n) = sum x i + sum (gaussMap^[i] x) n := birkhoffSum_add ..
  by_cases hj : N ≤ n ∧ B*log (size i) ≤ n
  · obtain ⟨h₁,h₂⟩ := abs_le.mp (hN n hj.1 x hx i hj.2)
    unfold time
    rw [abs_le]
    constructor <;> linarith only [hd,h₁,h₂,(hv.logQ i).1,(hv.logQ i).2,
      (hv.logQ (i+n)).1,(hv.logQ (i+n)).2,hf,hg,two i]
  have hk : (n:ℝ) ≤ L*log (size i) := by
    have hu : (N:ℝ) ≤ N/log 2*log (size i) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hl]
      gcongr
      exact size_le i
    unfold L
    rw [add_mul]
    rcases not_and_or.mp hj with h|h
    · exact (Nat.cast_le.mpr (not_le.mp h).le).trans
        (hu.trans (le_add_of_nonneg_left (by positivity)))
    exact (not_le.mp h).le.trans (le_add_of_nonneg_right (by positivity))
  have hy := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)
  have hh := monotone x (Nat.le_add_right i n)
  have hu := hM x hx i n
  unfold time at *
  rw [abs_le]
  constructor <;> linarith only [hh,hf,hg,ha,hy,hu,mul_le_mul_of_nonneg_left hk ht.le,
    mul_le_mul_of_nonneg_left hk hm,mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)]

theorem difference (hr : Watch.Regular S) (he : 0 < ε) :
    ∃ D ≥ 0, ∀ x ∈ S, ∀ i n : ℕ,
      |time x n-time x i-h*((n:ℝ)-i)| ≤ ε*|(n:ℝ)-i|+D*log (size i) := by
  obtain ⟨D,hD,hd⟩ := extended hr he
  refine ⟨D,hD,fun x hx i n => ?_⟩
  rcases le_total i n with h₁|h₁
  · have h₂ := hd x hx i (n-i)
    rw [Nat.add_sub_of_le h₁,Nat.cast_sub h₁] at h₂
    rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁ : (i:ℝ) ≤ n))]
  have h₂ := hd x hx n (i-n)
  rw [Nat.add_sub_of_le h₁,Nat.cast_sub h₁] at h₂
  rw [abs_sub_comm (n:ℝ),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁)),
    show time x n-time x i-h*((n:ℝ)-i) = -(time x i-time x n-h*((i:ℝ)-n)) by ring,abs_neg]
  refine h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hD))
  exact log_le_log (size_pos _) (by unfold size; gcongr)

end
end Tidal.Tally
