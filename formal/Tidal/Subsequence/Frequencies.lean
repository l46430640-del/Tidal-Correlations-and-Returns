import Tidal.Subsequence.Runs
import Tidal.Mixing.Kernel
import Tidal.Deviation.Labels

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing
open Deviation (Pair bit mbit invariant)
open scoped ENNReal Classical

def markCount (n m k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, if seen n x j k then (1:ℝ) else 0

theorem count_bounds (n m k : ℕ) (x : ℝ) :
    markCount n m k x ≤ (visits k n x).card ∧
    ((visits k n x).card:ℝ) - markCount n m k x ≤ max ((number x n:ℝ)+1-m) 0 := by
  let s := (visits k n x).image (number x)
  have he : s.card = (visits k n x).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h
    exact Nat.add_right_cancel
      (same_end (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h)
  have hs : (Finset.range m).filter (fun j => seen n x j k) = s ∩ Finset.range m := by
    ext a
    simp [s,visits,seen]
    grind
  have hu : s \ Finset.range m ⊆ Finset.Ico m (number x n+1) := by
    intro a ha
    obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Ico.mpr ⟨le_of_not_gt fun ht => hj (Finset.mem_range.mpr ht),
      Nat.lt_succ_of_le (mono x (Finset.mem_range.mp (Finset.mem_filter.mp h).1).le)⟩
  rw [markCount,Finset.sum_boole,hs,← he]
  refine ⟨Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left),?_⟩
  have hl := Finset.card_le_card hu
  rw [Nat.card_Ico,Finset.card_sdiff,Finset.inter_comm] at hl
  rw [← Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
  refine (Nat.cast_le (α := ℝ) |>.mpr hl).trans ?_
  rcases le_total m (number x n+1) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    exact le_max_left ..
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact le_max_right ..

theorem m_crest (k : ℕ) : MeasurableSet {x | crest k x} := by
  induction k with
  | zero => exact (measurableSet_eq_fun mbit (mbit.comp measurable_gaussMap)).compl
  | succ k ih =>
    exact (measurableSet_eq_fun mbit (mbit.comp measurable_gaussMap)).inter
      (measurable_gaussMap ih)

theorem m_number (n : ℕ) : Measurable fun x => number x n := by
  induction n with
  | zero =>
    simp_rw [zero_number]
    exact (measurable_of_countable Bool.toNat).comp mbit
  | succ n ih =>
    simp_rw [next]
    exact ih.add (Measurable.ite ((measurable_gaussMap.iterate n) (m_crest 0))
      measurable_const measurable_const)

theorem m_seen (n j k : ℕ) : MeasurableSet {x | seen n x j k} := by
  simp only [seen,ofPred_exists,ofPred_and]
  refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ ?_
  · by_cases hi : i < n <;> simp [hi]
  exact (measurableSet_eq_fun (m_number i) measurable_const).inter
    ((measurable_gaussMap.iterate i) (m_crest k))

def freq (k : ℕ) := γ.real {x | crest k x}

def width (n : ℕ) := ⌊freq 0 * n⌋₊

theorem width_limit : Tendsto (fun n => (width n:ℝ)/n) atTop (𝓝 (freq 0)) :=
  (tendsto_nat_floor_mul_div_atTop (show 0 ≤ freq 0 from measureReal_nonneg)).comp
    tendsto_natCast_atTop_atTop

theorem frequency (k : ℕ) : ∀ᵐ x ∂γ,
    Tendsto (fun n => ((visits k n x).card:ℝ)/n) atTop (𝓝 (freq k)) := by
  have ht := pointwise _ _ inferInstance _ ergodic_gaussMap _
    ((integrable_const (1:ℝ)).indicator (m_crest k))
  simp only [integral_indicator (m_crest k),setIntegral_const,smul_eq_mul,mul_one] at ht
  filter_upwards [ht] with x hx
  exact hx.congr fun n => by
    simp [birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div,indicator,visits]

theorem tracked (k : ℕ) : ∀ᵐ x ∂γ, Tendsto (fun n => markCount n (width n) k x/n)
    atTop (𝓝 (freq k)) := by
  filter_upwards [frequency k,frequency 0] with x hk hx
  have ht : Tendsto (fun n => ((number x n:ℝ)+1)/n) atTop (𝓝 (freq 0)) := by
    have hf := hx.add (tendsto_const_nhds (x := ((bit x).toNat:ℝ)+1) |>.div_atTop
      tendsto_natCast_atTop_atTop)
    rw [add_zero] at hf
    exact hf.congr fun n => by simp [number,add_div,add_assoc]
  have hu := ((ht.sub width_limit).max (tendsto_const_nhds (x := (0:ℝ))))
  rw [sub_self,max_self] at hu
  have hv := hk.sub hu
  rw [sub_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hv hk ?_ ?_
  · intro n
    have h := (count_bounds n (width n) k x).2
    dsimp
    rw [← sub_div,← zero_div (n:ℝ),max_div_div_right (Nat.cast_nonneg n),
      ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _)
  intro n
  exact div_le_div_of_nonneg_right (count_bounds ..).1 (Nat.cast_nonneg _)

def positions (n j k : ℕ) := {x | seen n x j k}

def hits (n k : ℕ) := ∑ j ∈ Finset.range (width n), γ.real (positions n j k)

theorem hits_lim (k : ℕ) :
    Tendsto (fun n => hits n k/n) atTop (𝓝 (freq k)) := by
  let f (n : ℕ) (x : ℝ) := markCount n (width n) k x/n
  have he (n : ℕ) (x : ℝ) : markCount n (width n) k x =
      ∑ j ∈ Finset.range (width n), (positions n j k).indicator (fun _ => (1:ℝ)) x := rfl
  have hi (n j : ℕ) := (integrable_const (μ := γ) (1:ℝ)).indicator (m_seen n j k)
  have hm (n : ℕ) : Integrable (f n) γ := by
    unfold f
    simp_rw [he]
    exact (integrable_finsetSum _ fun j _ => hi n j).div_const _
  have hl (n : ℕ) (x : ℝ) : ‖f n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f markCount; positivity)]
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    refine (count_bounds ..).1.trans (Nat.cast_le.mpr ?_)
    simpa [visits] using Finset.card_le_card (show visits k n x ⊆ Finset.range n from
      Finset.filter_subset ..)
  have hv := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => freq k)
    (fun _ => 1) (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (hl n)) (tracked k)
  rw [integral_const,probReal_univ,one_smul] at hv
  refine hv.congr fun n => ?_
  unfold f hits
  simp_rw [he]
  unfold positions
  rw [integral_div,integral_finsetSum _ (fun j _ => hi n j)]
  simp only [integral_indicator (m_seen ..),setIntegral_const,smul_eq_mul,mul_one]

end
end Tidal.Subsequence
