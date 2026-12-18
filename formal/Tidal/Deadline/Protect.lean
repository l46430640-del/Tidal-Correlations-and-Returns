import Tidal.Deadline.Cover
import Tidal.Deadline.Follows
import Tidal.Budget.Last

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Budget (charge debit fee)

variable {x y s B H M r : ℝ} {n : ℕ}

private theorem inside {ρ : ℝ} (hx : Point x) (hr : 0 < r)
    (he : gaussMap^[n] x ∉ guards r) (hp : 0 < ρ) (hb : ρ ≤ r)
    (hd : 4*|x-y| < exp (-sum x n)*ρ^2) :
    y ∈ Ioo (0:ℝ) 1 ∧ |gaussMap^[n] x-gaussMap^[n] y| ≤ ρ^2 := by
  have hz := hx.iter n
  have hs {t} (ht : |gaussMap^[n] x-t| ≤ ρ^2) :=
    (safe hz hr (original he) (ht.trans (pow_le_pow_left₀ hp.le hb _))).1
  have hu : gaussMap^[n] x ∈ Ioo (ρ^2) (1-ρ^2) := by
    constructor
    · by_contra! h
      exact lt_irrefl _ (hs (t := 0) (by rwa [sub_zero,abs_of_pos hz.1.1])).1
    by_contra! h
    exact lt_irrefl _ (hs (t := 1) (by rw [abs_le]; constructor <;> linarith [hz.1.2,sq_nonneg ρ])).2
  have h₀ : exp (-sum x n) ≤ 2*len x n := by
    rw [← le_log_iff_exp_le (mul_pos zero_lt_two (len_pos _ _)),
      log_mul two_ne_zero (len_pos _ _).ne']
    linarith only [(abs_le.mp (hx.information n)).2]
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := local_inverse hx (sq_pos_of_pos hp) hu.1.le hu.2.le
    (y := y) (by linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg ρ),hd])
  have ht0 : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hh := cancel_word (word x n).val (word x n).property.2 ht0
  rw [(word x n).property.1] at hh
  change gaussMap^[n] (branch x n t) = t at hh
  rw [hh,abs_le]
  exact ⟨cyl_sub (word x n) ⟨t,ht0,rfl⟩,by constructor <;> linarith⟩

def spend (B x : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, fee B (gaussMap^[i] x)

theorem monotone (hB : 0 < B) (x : ℝ) : Monotone (spend B x) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [spend,spend,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (Budget.fee_range hB _).1

theorem flat (B x : ℝ) (n : ℕ) (hB : 0 < B) : spend B x n ≤ n*B := by
  rw [spend,show (n:ℝ)*B = ∑ _i ∈ Finset.range n, B by simp]
  apply Finset.sum_le_sum
  intro i _
  exact (Budget.fee_range hB _).2

def surcharge (L : ℕ) := 2*log 4*L

theorem surcharge_nonneg (L : ℕ) : 0 ≤ surcharge L :=
  mul_nonneg (mul_nonneg zero_le_two (log_nonneg (by norm_num))) (Nat.cast_nonneg _)

private theorem one {L : ℕ} (hs : 0 < s) (hs' : s ≤ 1) (hx : Point x)
    (he : x ∉ risk s (charge s B) H)
    (h : H+(spend B x n+surcharge L) ≤ s*(M-5)) (hy : |y-x| ≤ 8*exp (-M)) :
    y ∈ Ioo (0:ℝ) 1 ∧ bit (gaussMap^[n] y) = bit (gaussMap^[n] x) ∧
      digit y n = digit x n ∧ preview (gaussMap^[n] y) = flag (gaussMap^[n+1] x) ∧
      Follows (gaussMap^[n+1] x) (gaussMap^[n+1] y) L := by
  let u := Watch.run (charge s B) n x
  let r := exp ((u-H)/(2*s))
  have ha : gaussMap^[n] x ∉ guards r := fun hd => he (mem_iUnion.mpr ⟨n,hd⟩)
  have hl : 4*|x-y| < exp (-sum x n)*(shrink L r)^2 := by
    rw [abs_sub_comm]
    have hf : 32 < exp (4:ℝ) := by
      rw [← log_lt_iff_lt_exp (by norm_num),show (32:ℝ) = 2^5 by norm_num,log_pow]
      norm_num
      linarith only [log_two_lt_d9]
    calc
      _ ≤ 32*exp (-M) := by linarith
      _ < exp (4:ℝ)*exp (-M) := mul_lt_mul_of_pos_right hf (exp_pos _)
      _ ≤ _ := by
        have h₁ : (shrink L r)^2 = exp ((u-H)/s - surcharge L) := by
          rw [shrink,mul_pow,show r^2 = exp ((u-H)/s) by
            unfold r
            rw [sq,← exp_add]
            congr 1
            ring,exp_sub,div_eq_inv_mul (exp _)]
          congr 1
          rw [surcharge,mul_comm _ (L:ℝ),exp_nat_mul,two_mul,exp_add,exp_log (by norm_num)]
          rw [← sq,pow_right_comm,one_div,inv_pow,inv_pow]
        rw [← exp_add,h₁,← exp_add,exp_le_exp]
        have hh := mul_le_of_le_one_left (surcharge_nonneg L) hs'
        have hb := debit hs hx B n
        unfold spend at h
        unfold u
        field_simp
        linarith only [h,hh,hb]
  obtain ⟨hv,hw⟩ := inside hx (exp_pos _) ha (shrink_pos L (exp_pos _))
    (shrink_bound L (exp_pos _)) hl
  obtain ⟨_,hb,hd,hf,hg⟩ := following (hx.iter n) (exp_pos _) ha hw
  simp only [Function.iterate_succ_apply' gaussMap n]
  exact ⟨hv,hb,hd,hf,hg⟩

/-- All digits and bits to n, the next flag, and as many further
bits as needed up to the next one, for a fixed additive price. -/
theorem protect {L : ℕ} (hs : 0 < s) (hs' : s ≤ 1) (hB : 0 < B) (hx : Point x)
    (he : x ∉ risk s (charge s B) H)
    (h : H+(spend B x n+surcharge L) ≤ s*(M-5)) (hy : |y-x| ≤ 8*exp (-M)) :
    Watch.Horizon.Matches x y n ∧
      preview (gaussMap^[n] y) = flag (gaussMap^[n+1] x) ∧
      Follows (gaussMap^[n+1] x) (gaussMap^[n+1] y) L := by
  have hf := one hs hs' hx he h hy
  refine ⟨⟨hf.1,fun i hi => ?_⟩,hf.2.2.2⟩
  have hg := one hs hs' hx he ((add_le_add_right
    (add_le_add_left (monotone hB x hi) (surcharge L)) H).trans h) hy
  exact ⟨hg.2.1,hg.2.2.1⟩

end
end Tidal.Deadline
