import Tidal.Sampling.Counts
import Tidal.Fluctuation.Words

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

variable {k l m i j N : ℕ}

scoped instance wordSpace (k : ℕ) : MeasurableSpace (GaussWords k) := ⊤

scoped instance wordPoint (k : ℕ) : MeasurableSingletonClass (GaussWords k) :=
  ⟨fun _ => trivial⟩

abbrev Window (k l : ℕ) := GaussWords k × GaussWords l

def sample (k l : ℕ) (p : Pair) (i : ℕ) : Window k l :=
  words k l (moves i i p)

theorem word_measurable (k : ℕ) : Measurable (fun x => word x k) := by
  apply measurable_to_countable
  intro y
  change MeasurableSet {x | word x k = word y k}
  simp only [← same_word,Agree,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  have hm : Measurable (fun x => max 1 (digit x i)) :=
    measurable_const.max ((measurable_const.div (measurable_gaussMap.iterate i)).nat_floor)
  have he : {x | digits x i = digits y i} = {x | max 1 (digit x i) = max 1 (digit y i)} := by
    ext x
    exact ⟨fun h => congrArg PNat.val h,fun h => Subtype.ext h⟩
  rw [he]
  exact measurableSet_eq_fun hm
    (measurable_const (a := max 1 (digit y i)))

theorem sample_meas (k l i : ℕ) : Measurable (fun p => sample k l p i) :=
  (((word_measurable k).comp measurable_fst).prodMk
    ((word_measurable l).comp measurable_snd)).comp (measurable_moves i i)

theorem hit_meas (k l i j : ℕ) :
    Measurable (fun p => hit (sample k l p i) (sample k l p j)) :=
  Measurable.ite (measurableSet_eq_fun (sample_meas ..) (sample_meas ..))
    measurable_const measurable_const

theorem total_meas (N k l : ℕ) : Measurable (fun p => total N (sample k l p)) :=
  Finset.measurable_fun_sum (Finset.range N) fun i _ => measurable_const.sub
    (Finset.measurable_fun_sum (Finset.range N) fun j _ => hit_meas k l j i).log

theorem total_int (N k l : ℕ) :
    Integrable (fun p => total N (sample k l p)) invariant := by
  apply (integrable_const ((N:ℝ)*log N)).mono' (total_meas ..).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (total_mem ..).1]
  exact (total_mem ..).2

open Fluctuation

theorem hamming_word (x y : ℝ) (hk : k ≤ m) (h : hamming m x y < 1) :
    word x k = word y k := by
  apply same_word.mp
  intro i hi
  have he : token (gaussMap^[i] x) = token (gaussMap^[i] y) := by
    by_contra he
    have ht := Finset.single_le_sum (s := Finset.range m)
      (f := fun j => loss (gaussMap^[j] x) (gaussMap^[j] y))
      (fun _ _ => token_loss ..) (Finset.mem_range.mpr (hi.trans_le hk))
    rw [loss,if_neg he] at ht
    exact h.not_ge ht
  have hd : digit x i = digit y i := congrArg Prod.fst he
  apply Subtype.ext
  exact congrArg (max (1:ℕ)) hd

theorem changes_bound (x x' y y' : ℝ) (hk : k ≤ m) (hl : l ≤ m) (hm : m ≤ N) :
    ((changes N (sample k l (x,y)) (sample k l (x',y'))).card:ℝ) ≤
      m*(hamming (2*N) x x'+hamming (2*N) y y') := by
  have hfit : Subsequence.Fits N N id := ⟨strictMono_id,fun _ h => h⟩
  rw [changes,← Finset.sum_boole,mul_add]
  apply le_trans _ (add_le_add (marked_hamming hfit hm x x') (marked_hamming hfit hm y y'))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  next he =>
    by_contra! ht
    exact he (Prod.ext (hamming_word _ _ hk (lt_of_le_of_lt
      (le_add_of_nonneg_right (hamming_nonneg ..)) ht))
      (hamming_word _ _ hl (lt_of_le_of_lt (le_add_of_nonneg_left (hamming_nonneg ..)) ht)))
  exact add_nonneg (hamming_nonneg ..) (hamming_nonneg ..)

def normFactor (N m : ℕ) := ((2*N:ℕ):ℝ)*m*(log N+1)

def score (N m k l : ℕ) (p : Pair) := total N (sample k l p) / normFactor N m

theorem norm_pos (hn : 0 < N) (hm : 0 < m) : 0 < normFactor N m := by
  have hl := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  unfold normFactor
  positivity

theorem sensitive (hk : k ≤ m) (hl : l ≤ m) (hp : 0 < m) (hm : m ≤ N) :
    Sensitive (2*N) (1/((2*N:ℕ):ℝ)) (score N m k l) := by
  have hn := hp.trans_le hm
  have ha := norm_pos hn hp
  have hb := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  refine ⟨(total_meas ..).div_const _,fun p => ?_,fun x x' y y' => ?_⟩
  · refine ⟨div_nonneg (total_mem ..).1 ha.le,
      div_le_one_of_le₀ ((total_mem ..).2.trans ?_) ha.le⟩
    exact mul_le_mul ((Nat.cast_le.mpr (show N ≤ 2*N by omega)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hp)))
      (by linarith) hb (by positivity)
  rw [score,score,← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  refine (sensitivity ..).trans ((mul_le_mul_of_nonneg_right
    (changes_bound _ _ _ _ hk hl hm) (by positivity)).trans_eq ?_)
  unfold normFactor
  field_simp

end
end Tidal.Sampling
