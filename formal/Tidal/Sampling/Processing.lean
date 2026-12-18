import Tidal.Sampling.Measured

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory
open scoped Classical ENNReal

/-! Data processing for two finite lists. It suffices that equality
in the finer list implies equality in the coarser one. -/

variable {α β γ : Type*} {f : ℕ → α} {g : ℕ → β} {z : ℕ → γ}

def freq (N : ℕ) (f : ℕ → α) (i : ℕ) := visits N f (f i)

def pairs (f : ℕ → α) (g : ℕ → β) (i : ℕ) := (f i,g i)

theorem row (N : ℕ) (g : ℕ → β) (hf : ∀ i j, f i = f j → z i = z j) (j : ℕ) :
    (∑ i ∈ Finset.range N, hit (f j) (f i)*freq N (pairs z g) i /
      (freq N (pairs f g) i * freq N z i)) ≤ 1 := by
  have he (i k : ℕ) :
      hit (f j) (f i)*hit (pairs z g k) (pairs z g i) /
          (freq N (pairs f g) i * freq N z i) =
        hit (z k) (z j) / freq N z j *
          (hit (f j,g k) (pairs f g i) / freq N (pairs f g) i) := by
    by_cases hj : f j = f i
    · rw [show freq N z j = freq N z i by rw [freq,freq,hf _ _ hj],hf _ _ hj,hj]
      simp only [hit,pairs,Prod.mk.injEq,true_and,if_true,one_mul,ite_and]
      split <;> simp [div_eq_mul_inv]
    simp [hit,pairs,hj]
  have hm (i) : freq N (pairs z g) i =
      ∑ k ∈ Finset.range N, hit (pairs z g k) (pairs z g i) := rfl
  simp_rw [hm,Finset.mul_sum,Finset.sum_div,he]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ k ∈ Finset.range N, hit (z k) (z j) / freq N z j) ?_ ?_
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (div_nonneg (hit_mem ..).1 (visits_nonneg ..))
      (one_charge N (pairs f g) (f j,g k))
  rw [← Finset.sum_div]
  exact div_self_le_one _

theorem process_left (N : ℕ) (g : ℕ → β) (hf : ∀ i j, f i = f j → z i = z j) :
    information N z g ≤ information N f g := by
  have hr : (∑ i ∈ Finset.range N, freq N f i*freq N (pairs z g) i /
      (freq N (pairs f g) i*freq N z i)) ≤ N := by
    have he (i) : freq N f i = ∑ j ∈ Finset.range N, hit (f j) (f i) := rfl
    simp_rw [he,Finset.sum_mul,Finset.sum_div]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s := Finset.range N) fun j _ => row N g hf j
  have ht : total N z + total N (pairs f g) - (total N f + total N (pairs z g)) ≤ 0 := by
    have ha : (∑ i ∈ Finset.range N, (freq N f i*freq N (pairs z g) i /
        (freq N (pairs f g) i*freq N z i)-1)) ≤ 0 := by
      simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
        mul_one,sub_nonpos] using hr
    apply le_trans _ ha
    simp only [total,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    replace hi := Finset.mem_range.mp hi
    have h₁ : 0 < freq N f i := visits_pos hi f
    have h₂ : 0 < freq N (pairs z g) i := visits_pos hi _
    have h₃ : 0 < freq N (pairs f g) i := visits_pos hi _
    have h₄ : 0 < freq N z i := visits_pos hi z
    have hx := log_le_sub_one_of_pos (div_pos (mul_pos h₁ h₂) (mul_pos h₃ h₄))
    rw [log_div (by positivity) (by positivity),log_mul h₁.ne' h₂.ne', log_mul h₃.ne' h₄.ne'] at hx
    unfold surprise
    unfold freq at hx ⊢
    linarith only [hx]
  unfold information empirical
  rw [← add_div,← add_div,← sub_div,← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold pairs at ht
  linarith only [ht]

theorem swap (N : ℕ) (f : ℕ → α) (g : ℕ → β) :
    information N f g = information N g f := by
  have he := same_total N (pairs f g) (pairs g f) (fun _ _ => by simp [pairs,and_comm])
  unfold information empirical pairs at *
  rw [he,add_comm]

theorem process {ξ : Type*} {w : ℕ → ξ} (N : ℕ)
    (hf : ∀ i j, f i = f j → z i = z j) (hg : ∀ i j, g i = g j → w i = w j) :
    information N z w ≤ information N f g := by
  refine (process_left N w hf).trans ?_
  rw [swap,swap N f g]
  exact process_left N f hg

theorem self_info (N : ℕ) (f : ℕ → α) : information N f f = empirical N f := by
  have he := same_total N (pairs f f) f (fun _ _ => by simp [pairs])
  unfold pairs at he
  unfold information empirical
  rw [he,add_sub_cancel_right]

theorem upper (N : ℕ) (f : ℕ → α) (g : ℕ → β) : information N f g ≤ log N := by
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · simp [information,empirical]
  refine le_trans (b := empirical N f) ?_ ?_
  · rw [information,sub_le_iff_le_add,add_le_add_iff_left]
    exact div_le_div_of_nonneg_right
      (refine_total _ _ _ fun _ _ he => (Prod.mk.inj he).2) (Nat.cast_nonneg _)
  rw [empirical,div_le_iff₀ (by positivity),mul_comm]
  exact (total_mem ..).2

theorem nonnegative (N : ℕ) (f : ℕ → α) (g : ℕ → β) : 0 ≤ information N f g := by
  rw [← show empirical N (fun _ => ()) = 0 from ?_,← self_info]
  · exact process N (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  simp [empirical,total,surprise,visits,hit]

end
end Tidal.Sampling
