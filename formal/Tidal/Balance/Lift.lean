import Tidal.Balance.Measure

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Subsequence (firstYes yes_branch)
open Spelling (threshold)

/-- First admissible denominator for a one whose tail is x. -/
def start (x : ℝ) := (firstYes x : ℝ)+1+x
def series (f : ℝ → ℝ) (h : ℝ) := ∑' i : ℕ, 1/(h+i)^2*f (1/(h+i))
def lift (f : ℝ → ℝ) (x : ℝ) := series f (start x)

variable {A : Set ℝ} {f : ℝ → ℝ} {h x p : ℝ}

theorem start_range (hx : x ∈ J) : start x ∈ Icc (2.4142 : ℝ) 3.4143 := by
  unfold start firstYes
  split <;> rename_i h <;> norm_num <;> constructor <;>
    linarith [hx.1,hx.2,threshold.1.1,threshold.1.2]

theorem start_meas : Measurable start := by
  have hm : Measurable firstYes := Measurable.ite measurableSet_Iic measurable_const measurable_const
  unfold start
  fun_prop

theorem Law.sum (hf : Law f) (hh : 1 ≤ h) :
    HasSum (fun i : ℕ => 1/(h+i)^2*f (1/(h+i))) (series f h) := by
  obtain ⟨b,hb⟩ := hf.bound
  have : 0 < h := by linarith
  refine ((summable_nat_add_iff 1).mp ?_).hasSum
  apply (((summable_nat_add_iff 1).mpr ((squares_sum hh).mul_right b).summable)).of_nonneg_of_le
  · intro n
    have h' : 1/(h+↑(n+1:ℕ)) ∈ J :=
      ⟨(by positivity),(div_lt_one (by positivity)).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    exact mul_nonneg (by positivity) (hf.pos _ h')
  intro n
  have h' : 1/(h+↑(n+1:ℕ)) ∈ J :=
    ⟨(by positivity),(div_lt_one (by positivity)).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  exact mul_le_mul_of_nonneg_left (hb _ h') (by positivity)

theorem Law.lift (hf : Law f) : Law (lift f) := by
  obtain ⟨b,hb⟩ := hf.bound
  refine ⟨Measurable.tsum (fun i => by have := start_meas; have := hf.meas; fun_prop),?_,
    squares 1*b,?_⟩
  · intro x hx
    have : 1 < start x := by linarith [(start_range hx).1]
    refine tsum_nonneg (fun i => mul_nonneg (by positivity) (hf.pos _ ?_))
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩
  intro x hx
  have : 1 < start x := by linarith [(start_range hx).1]
  refine hasSum_le (fun i => ?_) (hf.sum this.le) ((squares_sum le_rfl).mul_right b)
  have he : 1/(start x+i) ∈ J :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩
  exact mul_le_mul (by gcongr) (hb _ he) (hf.pos _ he) (by positivity)

theorem Law.marked (hf : Law f) (A : Set ℝ) (hA : MeasurableSet A) : Law (A.indicator f) := by
  obtain ⟨b,hb⟩ := hf.bound
  refine ⟨hf.meas.indicator hA,fun x hx => ?_,max b 0,?_⟩
  · by_cases hx' : x ∈ A
    · simpa only [indicator_of_mem hx'] using hf.pos x hx
    simp [hx']
  intro x hx
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]
    exact le_max_of_le_left (hb x hx)
  simp [h]

private theorem dual (hf : Law f) (hA : MeasurableSet A) :
    load f (gaussMap ⁻¹' A) = load (fun x => series f (1+x)) A := by
  obtain ⟨b,hb⟩ := hf.bound
  have he : gaussMap ⁻¹' A =ᵐ[phase] ⋃ i : ℕ, arc (i+1) A :=
    volume_restrict_absolutelyContinuous_gaussMeasure.ae_le (gaussMap_preimage_ae A)
  let F (i : ℕ) (x : ℝ) := row (i+1) x*f (branch i x)
  have ha : HasSum (fun i => load (F i) A) (load (fun x => series f (1+x)) A) := by
    refine dominated (F := F) (b := b)
      (fun i => (row_law (by simp : (1:ℝ) ≤ i+1)).meas.mul (hf.meas.comp (branch_meas i)))
      (fun i x hx => ?_) (fun x hx => ?_) A
    · have hr := branch_open hx i
      have := hx.1
      dsimp only [F]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by unfold row; positivity) (hf.pos _ hr))]
      exact mul_le_mul (by unfold row; gcongr 2; linarith) (hb _ hr) (hf.pos _ hr) (by positivity)
    convert! hf.sum (show 1 ≤ 1+x by linarith [hx.1]) using 1
    ext i
    simp only [F,row,branch,gaussInv,show (i:ℝ)+1+x = 1+x+i by ring]
  rw [load,Measure.restrict_congr_set he,integral_iUnion
    (fun i => arc_meas _ hA) (gauss_inverse_images_disjoint inter_subset_right) hf.int.integrableOn,
    ← ha.tsum_eq]
  exact tsum_congr fun i => arc_integral (by simp) hA f

theorem transfer (hf : Law f) (hA : MeasurableSet A) :
    load f (prepend true A) = load (lift f) A := by
  let S := {x | bit x = true}
  have hm : MeasurableSet S := measurableSet_eq_fun mbit measurable_const
  have hr : load f (prepend true A) = load (S.indicator f) (gaussMap ⁻¹' A) := by
    rw [load,load,setIntegral_indicator hm,inter_comm]
    rfl
  rw [hr,dual (hf.marked S hm) hA]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae inside] with x hx
  let g (i : ℕ) := 1/(1+x+i)^2*S.indicator f (1/(1+x+i))
  have hi (j : ℕ) : 1/(1+x+j) ∈ S ↔ firstYes x ≤ j := by
    rw [← yes_branch hx]
    simp only [S,mem_ofPred_eq,branch,gaussInv,show (j:ℝ)+1+x = 1+x+j by ring]
  have hz : ∑ j ∈ Finset.range (firstYes x), g j = 0 := by
    apply Finset.sum_eq_zero
    intro i h
    dsimp only [g]
    rw [indicator_of_notMem (mt (hi i).mp (Finset.mem_range.mp h).not_ge),mul_zero]
  have he : HasSum (fun i => g (i+firstYes x)) (lift f x) := by
    convert! hf.sum (show 1 ≤ start x by linarith [(start_range hx).1]) using 1
    ext i
    dsimp only [g]
    rw [indicator_of_mem ((hi _).mpr (Nat.le_add_left ..)),Nat.cast_add,
      show 1+x+(i+↑(firstYes x))=start x+i by unfold start; ring]
  exact ((hf.marked S hm).sum (show 1 ≤ 1+x by linarith [hx.1])).unique
    (by simpa only [hz,zero_add] using he.sum_range_add)

theorem lift_flat (x : ℝ) : lift flat x = squares (start x) := by
  simp [lift,flat,series,squares]

theorem lift_ray (hp : p ∈ I) (hx : x ∈ J) : lift (ray p) x = squares (start x+p) := by
  have hs : 1 ≤ start x := by linarith [(start_range hx).1]
  refine ((ray_law hp).sum hs).unique ?_
  convert! squares_sum (show 1 ≤ start x+p by linarith [hp.1]) using 1
  ext i
  have : 0 < start x+i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have := hp.1
  unfold ray
  field_simp
  ring

end
end Tidal.Balance
