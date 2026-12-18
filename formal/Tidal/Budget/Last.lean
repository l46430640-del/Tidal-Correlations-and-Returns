import Tidal.Budget.Bill
import Tidal.Resolution.Density

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open Watch (run)
open Watch.Horizon (Matches)

variable {s B p x y : ℝ} {u n : ℕ}

theorem pay_until (hB : 0 < B) (hx : Point x) (hu : u ≤ n)
    (ht : ∀ k ∈ Ico u n, digit x k = 2) :
    ∑ i ∈ Finset.range n, fee B (gaussMap^[i] x) ≤ bill B (Subsequence.letter x) u := by
  have ha : ∑ i ∈ Finset.range u, fee B (gaussMap^[i] x) ≤ bill B (Subsequence.letter x) u :=
    Finset.sum_le_sum fun i _ => fee_low hB (hx.iter i)
  have hb : ∑ i ∈ Finset.range (n-u), fee B (gaussMap^[u+i] x) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi := Finset.mem_range.mp hi
    rw [fee,if_pos (show digit (gaussMap^[u+i] x) 0 = 2 from ht _ ⟨by omega,by omega⟩)]
  rw [show n = u+(n-u) by omega,Finset.sum_range_add,hb,add_zero]
  exact ha

private theorem fees (hB : 0 < B) (hx : Point x) (hu : u ≤ n)
    (ht : ∀ k ∈ Ico u n, digit x k = 2) :
    ∑ i ∈ Finset.range (n+3), fee B (gaussMap^[i] x) ≤
      bill B (Subsequence.letter x) u + 3*B := by
  have hc : ∑ i ∈ Finset.range 3, fee B (gaussMap^[n+i] x) ≤ 3*B := by
    rw [show 3*B = ∑ _i ∈ Finset.range 3, B by simp]
    apply Finset.sum_le_sum
    intro i _
    exact (fee_range hB _).2
  rw [Finset.sum_range_add]
  exact add_le_add (pay_until hB hx hu ht) hc

theorem debit (hs : 0 < s) (hx : Point x) (B : ℝ) (n : ℕ) :
    s*sum x n ≤ run (charge s B) n x +
      ∑ i ∈ Finset.range n, fee B (gaussMap^[i] x) + s := by
  have h₁ (k : ℕ) :
      s*cost (gaussMap^[k] x)+
          (s*potential (gaussMap^[k] x)-s*potential (gaussMap^[k+1] x)) ≤
        charge s B (gaussMap^[k] x)+fee B (gaussMap^[k] x) := by
    have hc := mul_le_mul_of_nonneg_left (corrected (hx.iter k)) hs.le
    rw [Function.iterate_succ_apply',charge]
    linarith only [hc]
  have h₂ := Finset.sum_le_sum (s := Finset.range n) (fun k _ => h₁ k)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun k => s*potential (gaussMap^[k] x)),Function.iterate_zero_apply,
    ← Finset.mul_sum] at h₂
  unfold sum run birkhoffSum
  linarith only [h₂,mul_le_mul_of_nonneg_left (ends_cost hx (hx.iter n)) hs.le]

private theorem paid (hs : 0 < s) (hB : 0 < B) (hx : Point x) (hu : u ≤ n)
    (ht : ∀ k ∈ Ico u n, digit x k = 2) :
    s*sum x (n+3) ≤ run (charge s B) (n+3) x + bill B (Subsequence.letter x) u + 3*B + s := by
  linarith only [debit hs hx B (n+3),fees hB hx hu ht]

-- The sum cannot stay bounded, so even an arbitrarily long terminal
-- run of digit two has an end. No bound on its length is required.
private theorem ends (hx : Point x) (u : ℕ) (w : ℝ)
    (h : ∀ k ≥ u, (∀ i ∈ Ico u k, digit x i = 2) → sum x (k+3) ≤ w) :
    ∃ k ≥ u, digit x k ≠ 2 := by
  by_contra! he
  have ht := ((tendsto_log_atTop.comp (Resolution.denom_top x)).const_mul_atTop
    two_pos).eventually (eventually_gt_atTop w)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop u).and
    ((tendsto_add_atTop_nat 3).eventually ht)).exists
  exact hk'.not_ge ((hx.logQ _).1.trans (h _ hk fun i hi => he i hi.1))

/-- One certificate for the bits and digits through the later of two
splits. The free run starts at offset u; n is the requested last test. -/
theorem protect {W : ℝ} (hs : 0 < s) (hB : 0 < B) (hx : Point x)
    (hc : x ∉ bad (charge s B) p)
    (hr : ∀ k ∈ Ico u n, digit x k = 2) (hw : bill B (Subsequence.letter x) u ≤ B*W)
    (hy : 4*|x-y| < exp (-((p+B*(W+3))/s+1))) : Matches x y n := by
  have h (k : ℕ) (hk : u ≤ k) (ht : ∀ j ∈ Ico u k, digit x j = 2) :
      sum x (k+3) ≤ (p+B*(W+3))/s+1 := by
    have he : run (charge s B) (k+3) x < p :=
      lt_of_not_ge fun e => hc (mem_iUnion.mpr ⟨k+3,e⟩)
    rw [← sub_le_iff_le_add,le_div_iff₀ hs]
    linarith only [he,hw,paid hs hB hx hk ht]
  obtain ⟨j,hj,hj'⟩ := ends hx u _ h
  obtain ⟨k,hk,hd,hn⟩ := first_of_bound (P := fun j => u ≤ j ∧ digit x j ≠ 2)
    (a := u) (b := j) (fun _ hj h => hj.not_ge h.1) ⟨j,le_rfl,hj,hj'⟩
  have hk' : n ≤ k :=
    le_of_not_gt fun e => hd.2 (hr k ⟨hk.1,e⟩)
  have hf := h k hk.1 fun j hj =>
    not_not.mp fun hj' => hn j hj.2 ⟨hj.1,hj'⟩
  have hw := Watch.Horizon.inside (k := k+1) hx
    (hy.trans_le (exp_le_exp.mpr (neg_le_neg hf)))
  refine ⟨cyl_sub _ hw,fun j hj => ⟨?_,(Watch.cylinder_step hx hw (by omega : j < k+1)).2.2.2⟩⟩
  exact Classical.byContradiction fun he => hd.2 (Watch.locked hx hw (Ne.symm he)
    (hj.trans hk') (Nat.lt_succ_self _))

end
end Tidal.Budget
