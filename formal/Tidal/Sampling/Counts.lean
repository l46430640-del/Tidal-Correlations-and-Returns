import Tidal.Entropy.Shannon

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! Empirical Shannon entropy over an arbitrary alphabet. We use the
unnormalized sum of surprises so that two samples can be joined without
keeping track of fractions at empty samples. -/

variable {α β : Type*} {N M i : ℕ} {f g : ℕ → α} {a : α}

def hit (x y : α) : ℝ := if x = y then 1 else 0

def visits (N : ℕ) (f : ℕ → α) (a : α) :=
  ∑ i ∈ Finset.range N, hit (f i) a

def surprise (N : ℕ) (f : ℕ → α) (i : ℕ) :=
  log N - log (visits N f (f i))

def total (N : ℕ) (f : ℕ → α) :=
  ∑ i ∈ Finset.range N, surprise N f i

def empirical (N : ℕ) (f : ℕ → α) := total N f / N

def information (N : ℕ) (f : ℕ → α) (g : ℕ → β) :=
  empirical N f + empirical N g - empirical N (fun i => (f i,g i))

theorem hit_mem (x y : α) : hit x y ∈ Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

theorem visits_nonneg (N : ℕ) (f : ℕ → α) (a : α) : 0 ≤ visits N f a :=
  Finset.sum_nonneg fun _ _ => (hit_mem ..).1

theorem visits_le (N : ℕ) (f : ℕ → α) (a : α) : visits N f a ≤ N := by
  simpa [visits,total] using (Finset.sum_le_sum (s := Finset.range N) (fun i _ => (hit_mem (f i) a).2))

theorem visits_one (hi : i < N) (f : ℕ → α) : 1 ≤ visits N f (f i) := by
  have he := Finset.single_le_sum (f := fun j => hit (f j) (f i))
    (fun _ _ => (hit_mem ..).1) (Finset.mem_range.mpr hi)
  simpa only [visits,hit,if_true] using he

theorem visits_pos (hi : i < N) (f : ℕ → α) : 0 < visits N f (f i) :=
  one_pos.trans_le (visits_one hi f)

theorem surprise_mem (hi : i < N) (f : ℕ → α) : surprise N f i ∈ Icc (0:ℝ) (log N) :=
  ⟨sub_nonneg.mpr (log_le_log (visits_pos hi f) (visits_le ..)),
    sub_le_self _ (log_nonneg (visits_one hi f))⟩

theorem total_mem (N : ℕ) (f : ℕ → α) : total N f ∈ Icc (0:ℝ) (N * log N) := by
  refine ⟨Finset.sum_nonneg fun _ h => (surprise_mem (Finset.mem_range.mp h) f).1,?_⟩
  simpa [visits,total] using (Finset.sum_le_sum (s := Finset.range N) fun i hi =>
    (surprise_mem (Finset.mem_range.mp hi) f).2)

theorem one_charge (N : ℕ) (f : ℕ → α) (a : α) :
    (∑ i ∈ Finset.range N, hit a (f i) / visits N f (f i)) ≤ 1 := by
  have he (i : ℕ) : hit a (f i) / visits N f (f i) = hit (f i) a / visits N f a := by
    by_cases h : f i = a
    · rw [h]
    simp [hit,h,Ne.symm h]
  simp_rw [he]
  rw [← Finset.sum_div]
  exact div_self_le_one (visits N f a)

theorem charge (N : ℕ) (f g : ℕ → α) (s : Finset ℕ) :
    (∑ i ∈ Finset.range N, (∑ j ∈ s, hit (g j) (f i)) / visits N f (f i)) ≤ s.card := by
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := s) fun j _ => one_charge N f (g j)

def changes (N : ℕ) (f g : ℕ → α) := (Finset.range N).filter fun i => f i ≠ g i

theorem diff_le (N : ℕ) (f g : ℕ → α) (a : α) :
    visits N g a ≤ visits N f a + ∑ j ∈ changes N f g, hit (g j) a := by
  rw [changes,Finset.sum_filter,visits,visits,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : f i = g i
  · rw [if_neg (not_not.mpr he),he,add_zero]
  rw [if_pos he]
  exact le_add_of_nonneg_left (hit_mem ..).1

theorem log_increment {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : y ≤ x+z) :
    log y - log x ≤ z/x := by
  rw [← log_div hy.ne' hx.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add,div_add_one hx.ne']
  exact div_le_div_of_nonneg_right (by linarith) hx.le

theorem change_le (N : ℕ) (f g : ℕ → α) :
    total N f - total N g ≤ (changes N f g).card * (log N+1) := by
  let s := changes N f g
  have hh (i : ℕ) (hi : i ∈ Finset.range N) :
      surprise N f i - surprise N g i ≤
        (if f i ≠ g i then log N else 0) +
          (∑ j ∈ s, hit (g j) (f i)) / visits N f (f i) := by
    replace hi := Finset.mem_range.mp hi
    by_cases he : f i = g i
    · rw [if_neg (not_not.mpr he),zero_add,surprise,surprise,← he,sub_sub_sub_cancel_left]
      apply log_increment (visits_pos hi f) _ (diff_le ..)
      rw [he]
      exact visits_pos hi g
    rw [if_pos he]
    exact (sub_le_self _ (surprise_mem hi g).1).trans ((surprise_mem hi f).2.trans
      (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => (hit_mem ..).1)
        (visits_pos hi f).le)))
  rw [total,total,← Finset.sum_sub_distrib,mul_add,mul_one]
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (charge ..)

theorem sensitivity (N : ℕ) (f g : ℕ → α) :
    |total N f - total N g| ≤ (changes N f g).card * (log N+1) := by
  have he : changes N g f = changes N f g := by
    ext i
    simp [changes,ne_comm]
  rw [abs_sub_le_iff]
  exact ⟨change_le ..,he ▸ change_le N g f⟩

def after (f : ℕ → α) (N : ℕ) (i : ℕ) := f (N+i)

theorem split_visits (N M : ℕ) (f : ℕ → α) (a : α) :
    visits (N+M) f a = visits N f a + visits M (after f N) a :=
  Finset.sum_range_add _ _ _

theorem partial_sum (N M : ℕ) (f g : ℕ → α) :
    |(∑ i ∈ Finset.range N,
       (log ((N:ℝ)+M) - log (visits N f (f i)+visits M g (f i)))) - total N f| ≤ M := by
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · simp [total]
  have hp : (0:ℝ) < N := by positivity
  have hm : (0:ℝ) ≤ M := by positivity
  have ht := log_increment hp (add_pos_of_pos_of_nonneg hp hm) le_rfl
  rw [total,← Finset.sum_sub_distrib,abs_le]
  constructor
  · have hu : (∑ i ∈ Finset.range N, visits M g (f i) / visits N f (f i)) ≤ M := by
      simpa [visits] using charge N f g (Finset.range M)
    refine (neg_le_neg hu).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have ha := visits_pos (Finset.mem_range.mp hi) f
    have hb := visits_nonneg M g (f i)
    have hc := log_increment ha (add_pos_of_pos_of_nonneg ha hb) le_rfl
    rw [surprise]
    linarith only [hc,log_le_log hp (le_add_of_nonneg_right hm)]
  refine le_trans (b := ∑ _i ∈ Finset.range N, ((M:ℝ)/N)) ?_ ?_
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [surprise]
    linarith only [ht,log_le_log (visits_pos (Finset.mem_range.mp hi) f)
      (le_add_of_nonneg_right (visits_nonneg M g (f i)))]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

theorem split_total (N M : ℕ) (f : ℕ → α) :
    |total (N+M) f - (total N f + total M (after f N))| ≤ (N:ℝ)+M := by
  rw [total,Finset.sum_range_add,add_sub_add_comm,add_comm (N:ℝ)]
  apply (abs_add_le ..).trans
  simp only [surprise,split_visits,Nat.cast_add]
  apply add_le_add (partial_sum N M f (after f N))
  simpa only [after,add_comm (M:ℝ),add_comm (visits M _ _)] using
    partial_sum M N (after f N) f

/-- This is the usual plug-in mutual information: each observed pair
contributes the log ratio of its observed joint and product frequencies. -/
theorem information_eq (N : ℕ) (f : ℕ → α) (g : ℕ → β) :
    information N f g = (∑ i ∈ Finset.range N,
      log ((visits N (fun j => (f j,g j)) (f i,g i)/N) /
        ((visits N f (f i)/N)*(visits N g (g i)/N)))) / N := by
  unfold information empirical total
  rw [← add_div,← sub_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  replace hi := Finset.mem_range.mp hi
  have hn : (0:ℝ) < N := by exact_mod_cast i.zero_le.trans_lt hi
  have hf := visits_pos hi f
  have hg := visits_pos hi g
  have hh : 0 < visits N (fun j => (f j,g j)) (f i,g i) :=
    visits_pos hi fun j => (f j,g j)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div hh.ne' hn.ne',log_div hf.ne' hn.ne',log_div hg.ne' hn.ne']
  unfold surprise
  ring

theorem refine_total (N : ℕ) (f : ℕ → α) (g : ℕ → β)
    (h : ∀ i j, g i = g j → f i = f j) : total N f ≤ total N g := by
  refine Finset.sum_le_sum fun i hi => sub_le_sub_left
    (log_le_log (visits_pos (Finset.mem_range.mp hi) g) ?_) _
  apply Finset.sum_le_sum
  intro j _
  by_cases he : g j = g i
  · simp [hit,h j i he,he]
  simp [hit,he]
  split <;> norm_num

theorem same_total (N : ℕ) (f : ℕ → α) (g : ℕ → β)
    (h : ∀ i j, f i = f j ↔ g i = g j) : total N f = total N g :=
  le_antisymm (refine_total _ _ _ fun i j => (h i j).mpr)
    (refine_total _ _ _ fun i j => (h i j).mp)

end
end Tidal.Sampling
