import Tidal.Sampling.Clipping

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

variable {N M k : ℕ} {δ : ℝ} {p : Pair}

def joint (p : Pair) (N k : ℕ) :=
  total N (column p.1 k) + total N (column p.2 k) - total N (sample k k p)

theorem joint_eq (x y : ℝ) (N k : ℕ) :
    information N (column x k) (column y k) = joint (x,y) N k/N := by
  rw [information,empirical,empirical,empirical,← add_div,← sub_div]
  rfl

theorem joint_split (p : Pair) (M N k : ℕ) :
    |joint p (M+N) k - (joint p M k + joint (moves M M p) N k)| ≤ 3*((M:ℝ)+N) := by
  have h₁ := split_total M N (column p.1 k)
  have h₂ := split_total M N (column p.2 k)
  have h₃ := split_total M N (sample k k p)
  have he (x : ℝ) : after (column x k) M = column (gaussMap^[M] x) k := by
    funext i
    rw [after,column,column,add_comm M i,Function.iterate_add_apply]
  have hf : after (sample k k p) M = sample k k (moves M M p) := by
    funext i
    simp only [after,sample,words,moves,Prod.map,add_comm M i,Function.iterate_add_apply]
  rw [he] at h₁ h₂
  rw [hf] at h₃
  simp only [joint,moves,Prod.map] at h₃ ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem diagonal (x : ℝ) (N k : ℕ) : total N (sample k k (x,x)) = total N (column x k) :=
  same_total _ _ _ fun _ _ => ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h h⟩

theorem at_edge {α : Type} {u v : ℕ → α}
    (he : ∀ i, i+k ≤ N → u i = v i) : (changes N u v).card ≤ k := by
  have hs : changes N u v ⊆ Finset.Ico (N-k) N := by
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
    have := mt (he i) hn
    exact Finset.mem_Ico.mpr ⟨by omega,Finset.mem_range.mp hi⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Nat.card_Ico]
  omega

theorem edge_small (hn : 0 < N) (hk : k ≤ ⌈log N⌉₊) :
    (k:ℝ)*(log N+1) ≤ 4*N := by
  have hp : (0:ℝ) < N := by positivity
  have h₁ := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  have ht := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at ht
  have hh := (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one h₁).le
  have hg : (k:ℝ) ≤ 2*√(N:ℝ) := by linarith
  apply (mul_le_mul hg (show log N+1 ≤ 2*√(N:ℝ) by linarith) (by positivity)
    (by positivity)).trans
  nlinarith [sq_sqrt hp.le]

def Copied (p : Pair) (N k : ℕ) (e : ℝ) :=
  |total N (column p.1 k)-N*reach N k| ≤ e ∧
  |total N (column p.2 k)-N*reach N k| ≤ e ∧
  |total N (sample k k p)-N*reach N k| ≤ e

theorem copied_short {r : ℝ} (hn : 0 < N) (hk : k ≤ ⌈log N⌉₊)
    (hg : Agree N p.1 p.2) (ht : |total N (column p.1 k) - N*reach N k| ≤ r) :
    Copied p N k (4*N+r) := by
  have he (i : ℕ) (hi : i+k ≤ N) : column p.2 k i = column p.1 k i :=
    same_word.mp (hg.symm.shift hi)
  have aux {α : Type} (f g : ℕ → α) (hs : ∀ i, i+k ≤ N → f i = g i)
      (hx : total N g = total N (column p.1 k)) :
      |total N f-N*reach N k| ≤ 4*N+r := by
    apply (abs_sub_le _ (total N g) _).trans
    refine add_le_add ((sensitivity ..).trans ?_) (by rwa [hx])
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (at_edge hs))
      (by linarith only [log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)])).trans (edge_small hn hk)
  exact ⟨ht.trans (le_add_of_nonneg_left (by positivity)),aux _ _ he rfl,
    aux _ (sample k k (p.1,p.1)) (fun i hi => Prod.ext rfl (he i hi)) (diagonal ..)⟩

theorem copied {r : ℝ} (hn : 0 < N) (hg : Agree N p.1 p.2)
    (ht : |total N (column p.1 (min k ⌈log N⌉₊))-N*reach N (min k ⌈log N⌉₊)| ≤ r) :
    Copied p N k (4*N+r) := by
  have hc := copied_short hn (min_le_right ..) hg ht
  rcases le_total k ⌈log N⌉₊ with h₁|h₁
  · rwa [min_eq_left h₁] at hc
  rw [min_eq_right h₁] at hc
  have hf : log N ≤ (⌈log N⌉₊:ℝ)*h :=
    (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) speed)
  have ha : Accurate p N ⌈log N⌉₊ (4*N+r) := by
    simp only [Accurate,Copied,reach_full hf le_rfl,
      reach_full hf (show ⌈log N⌉₊ ≤ 2*⌈log N⌉₊ by omega)] at hc ⊢
    exact hc
  have hb := ha.extend h₁ hf
  simp only [Accurate,Copied,reach_full hf h₁,
    reach_full hf (show ⌈log N⌉₊ ≤ 2*k by omega)] at hb ⊢
  exact hb

theorem Copied.joint_bound {r : ℝ} (hc : Copied p N k r) :
    |joint p N k-N*reach N k| ≤ 3*r := by
  unfold joint
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hc.1).1,(abs_le.mp hc.1).2,
    (abs_le.mp hc.2.1).1,(abs_le.mp hc.2.1).2,(abs_le.mp hc.2.2).1,(abs_le.mp hc.2.2).2]

theorem Accurate.joint_bound {r : ℝ} (hc : Accurate p N k r) :
    |joint p N k-N*(2*reach N k-reach N (2*k))| ≤ 3*r := by
  unfold joint
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hc.1).1,(abs_le.mp hc.1).2,
    (abs_le.mp hc.2.1).1,(abs_le.mp hc.2.1).2,(abs_le.mp hc.2.2).1,(abs_le.mp hc.2.2).2]

theorem both_checked (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ N ≥ K, ∀ k ≥ K, ∀ p, Checked N.sqrt p →
      |joint p N k-N*(2*reach N k-reach N (2*k))| ≤ 3*(δ*N*reach N k) ∧
        ∀ y, Agree N p.1 y →
          |joint (p.1,y) N k-N*reach N k| ≤ 3*(4*N+δ*N*reach N k) := by
  obtain ⟨M,h⟩ := checked_entropy hd
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventually_ge_atTop M).and
    (log_large.eventually (eventually_ge_atTop (M:ℝ)) |>.and (eventually_gt_atTop 0)))
  refine ⟨K,(hK K le_rfl).2.2,fun N hN k hk p hc =>
    ⟨(h N (hK N hN).1 k (hK k hk).1 p hc).joint_bound,fun y hg => ?_⟩⟩
  have hm : M ≤ min k ⌈log N⌉₊ :=
    le_min (hK k hk).1 (Nat.cast_le.mp ((hK N hN).2.1.trans (Nat.le_ceil _)))
  have hl : reach N (min k ⌈log N⌉₊) ≤ reach N k :=
    min_le_min (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) hpos.le) le_rfl
  exact (copied (p := (p.1,y)) (hK N hN).2.2 hg
    ((h N (hK N hN).1 _ hm p hc).1.trans (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ δ*N)))).joint_bound

end
end Tidal.Sampling
