import Tidal.Recurrence.Last

open Set Filter Topology Real
namespace Tidal.Recurrence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped Classical ENNReal

variable {r : ℕ → ℝ} {F : Finset ℕ}

theorem blur_sum (F : Finset ℕ) : ∑ k ∈ F, blur k ≤ 8 := by
  have h (k : ℕ) : blur k ≤ 4*(1/2:ℝ)^k := by
    have he : (1/2:ℝ)^(2*(k/2)+1) ≤ (1/2:ℝ)^k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at he
    rw [blur,show (1/4:ℝ) = (1/2)^2 by norm_num,← pow_mul]
    linarith
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [← Finset.mul_sum]
  have hp : 0 ≤ (1/2:ℝ) := by norm_num
  have hs : (1/2:ℝ) < 1 := by norm_num
  have hu := (summable_geometric_of_lt_one hp hs).sum_le_tsum F (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one hp hs] at hu
  linarith

theorem column (hr : 0 ≤ r) (F : Finset ℕ) (j : ℕ) :
    ∑ i ∈ F, weight r i j ≤ ∑ i ∈ F, r i + 8 := by
  let s := F.filter (· ≤ j)
  have hi : InjOn (fun i => j-i) (s : Set ℕ) := by
    intro x hx y hy he
    have := (Finset.mem_filter.mp hx).2
    have := (Finset.mem_filter.mp hy).2
    dsimp at he
    omega
  have hb := blur_sum (s.image fun i => j-i)
  rw [Finset.sum_image hi] at hb
  unfold weight
  rw [← Finset.sum_filter,Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun i _ _ => hr i)) hb

theorem visits_le (hr : ∀ i, r i ∈ Icc (0:ℝ) (1/8)) {i : ℕ} (hi : i ∈ F) :
    r i ≤ 2048 * ∑ j ∈ F, weight r i j*invariant.real (last r F j) := by
  have hm := mass (hr i)
  rw [← (preserve i).measureReal_preimage (zone_meas _).nullMeasurableSet] at hm
  have hl := (measureReal_mono (μ := invariant) (cover (r := r) hi) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hh := hl.trans (Finset.sum_le_sum fun j _ => charge (hr i).1 hi j)
  simp_rw [mul_assoc,← Finset.mul_sum] at hh
  unfold visits at hh
  linarith only [hm,hh]

theorem union_bound (hr : ∀ i, r i ∈ Icc (0:ℝ) (1/8)) (F : Finset ℕ) :
    ∑ i ∈ F, r i ≤ 2048*((∑ i ∈ F, r i) + 8)*invariant.real (⋃ i ∈ F, visits r i) := by
  refine (Finset.sum_le_sum fun _ hi => visits_le hr hi).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ j ∈ F, ((∑ i ∈ F, r i)+8)*invariant.real (last r F j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (column (fun i => (hr i).1) _ j) measureReal_nonneg
    _ ≤ _ := by
      rw [← Finset.mul_sum,← measureReal_biUnion_finset (disjoint r F) (fun _ _ => last_meas ..)]
      apply mul_le_mul_of_nonneg_left _ (add_nonneg (Finset.sum_nonneg fun i _ =>
        (hr i).1) (by norm_num))
      exact measureReal_mono (iUnion₂_mono fun i _ _ h => (mem_last.mp h).1) (measure_ne_top _ _)

end
end Tidal.Recurrence
