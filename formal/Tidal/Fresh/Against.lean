import Tidal.Fluctuation.Words
import Tidal.Streak.Alarm

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

open Subsequence (Fits)
open Fluctuation
variable {u v : ℕ → Bool} {n k : ℕ} {f g : ℕ → ℕ} {δ : ℝ}

def misses (u v : ℕ → Bool) (f g : ℕ → ℕ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, if u (f i) ≠ v (g i) then (1:ℝ) else 0

theorem misses_range (u v : ℕ → Bool) (f g : ℕ → ℕ) (k : ℕ) : misses u v f g k ∈ Icc (0:ℝ) k := by
  unfold misses
  refine ⟨Finset.sum_nonneg fun _ _ => by split <;> norm_num,?_⟩
  simpa using (Finset.sum_le_sum (s := Finset.range k) (g := fun _ => (1:ℝ))
    (f := fun i => if u (f i) ≠ v (g i) then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num))

def compare (u : ℕ → Bool) (n k : ℕ) (f g : ℕ → ℕ) (p : Pair) :=
  misses u (bits p.2) f g k / n

def diff (b : Bool) (z : ℝ) := if b ≠ bit z then (1:ℝ) else 0

theorem diff_eq (b : Bool) : diff b = (Tidal.cell (!b)).indicator (fun _ => (1:ℝ)) := by
  funext z
  cases b <;> by_cases h : z < median <;> simp [diff,bit,Tidal.cell,indicator,h] <;>
    unfold median at h <;> linarith

theorem diff_meas (b : Bool) : Measurable (diff b) := by
  rw [diff_eq]
  exact measurable_const.indicator (measurable_cell _)

theorem sensitive (u : ℕ → Bool) (f : ℕ → ℕ) (hg : Fits n k g) :
    Sensitive n (1/n) (compare u n k f g) := by
  constructor
  · exact (Finset.measurable_fun_sum (Finset.range k) fun i _ =>
      (diff_meas (u (f i))).comp ((measurable_gaussMap.iterate (g i)).comp measurable_snd)).div_const n
  · intro p
    obtain ⟨ha,hb⟩ := misses_range u (bits p.2) f g k
    exact ⟨div_nonneg ha (by positivity),div_le_one_of_le₀
      (hb.trans (Nat.cast_le.mpr hg.size)) (by positivity)⟩
  intro x x' y y'
  rw [compare,compare,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg _),
    one_div,← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [misses,misses,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_ ((hg.sample y y').trans
    (le_add_of_nonneg_left (hamming_nonneg ..))))
  refine Finset.sum_le_sum fun i _ => ?_
  unfold loss
  by_cases he : token (gaussMap^[g i] y) = token (gaussMap^[g i] y')
  · have ht : bits y (g i) = bits y' (g i) := congrArg Prod.snd he
    dsimp only
    rw [ht,sub_self,abs_zero,if_pos he]
  rw [if_neg he]
  split_ifs <;> norm_num

theorem mean (u : ℕ → Bool) (n k : ℕ) (f g : ℕ → ℕ) :
    (∫ p, compare u n k f g p ∂invariant) = k / 2 / n := by
  let A i := (fun p : Pair => gaussMap^[g i] p.2) ⁻¹' Tidal.cell (!(u (f i)))
  have hp (i) : MeasurePreserving (fun p : Pair => gaussMap^[g i] p.2) invariant gaussMeasure :=
    (measurePreserving_gaussMap.iterate _).comp measurePreserving_snd
  have hm (i) : MeasurableSet (A i) := (hp i).measurable (measurable_cell _)
  let F i := (A i).indicator (fun _ => (1:ℝ))
  have he (p : Pair) (i : ℕ) :
      (if u (f i) ≠ bits p.2 (g i) then (1:ℝ) else 0) = F i p := by
    change diff _ _ = _
    rw [diff_eq]
    simp [F,A,indicator]
  have hi (i : ℕ) : Integrable (F i) invariant := (integrable_const _).indicator (hm _)
  have ht (i : ℕ) : (∫ p, F i p ∂invariant) = 1/2 := by
    unfold F
    rw [integral_indicator (hm i),setIntegral_const,
      smul_eq_mul,mul_one,measureReal_def]
    exact (congrArg ENNReal.toReal ((hp i).measure_preimage
      (measurable_cell _).nullMeasurableSet)).trans (fair _)
  simp only [compare,misses,he,integral_div,integral_finsetSum _ (fun i _ => hi i),ht,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

def bad (u : ℕ → Bool) (n k : ℕ) (f g : ℕ → ℕ) (δ : ℝ) :=
  {y : ℝ | δ*n ≤ |misses u (bits y) f g k - k/2|}

theorem one_bound (hd : 0 < δ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : ℕ → Bool) k (f g : ℕ → ℕ), Fits n k g →
      phase (bad u n k f g δ) ≤ ENNReal.ofReal (exp (-c*n)) := by
  obtain ⟨c,hc,he⟩ := exponential hd
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hp u k f g hg
  have ht := hn _ (sensitive u f hg)
  have h : univ ×ˢ bad u n k f g δ ⊆ deviates (compare u n k f g) δ := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change δ ≤ |compare u n k f g (x,y)-_|
    rw [mean,compare,← sub_div,abs_div,abs_of_pos (show 0 < (n:ℝ) by positivity),
      le_div_iff₀ (by positivity)]
    exact hy
  have hh := (measure_mono h).trans ht
  rwa [area,Measure.prod_prod,measure_univ,one_mul] at hh

end
end Tidal.Fresh
