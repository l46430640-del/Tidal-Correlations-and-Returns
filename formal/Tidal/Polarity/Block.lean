import Tidal.Polarity.Dynamics
import Mathlib.Dynamics.BirkhoffSum.NormedSpace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}

section
variable {X : Type} {T : X → X} {f : X → ℝ} {C : ℝ}

abbrev avg (T : X → X) (f : X → ℝ) (m : ℕ) (p : X) :=
  birkhoffAverage ℝ T f m p

theorem formula (T : X → X) (f : X → ℝ) (m : ℕ) (p : X) :
    avg T f m p = (∑ i ∈ Finset.range m, f (T^[i] p))/m := by
  simp only [avg,birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div]

theorem bound (hf : ∀ p, |f p| ≤ C) (p : X) (m : ℕ) : |avg T f m p| ≤ C := by
  have hp := (abs_nonneg _).trans (hf p)
  rw [formula,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  by_cases hm : m = 0
  · simpa [hm] using hp
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)),mul_comm]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_card_nsmul (Finset.range m) _ C (fun i _ => hf (T^[i] p))

theorem translates (hf : ∀ p, |f p| ≤ C) (p : X) (k : ℕ) :
    Tendsto (fun n => avg T f n (T^[k] p)-avg T f n p) atTop (𝓝 0) := by
  have hh : Bornology.IsBounded (range f) := by
    apply (isBounded_closedBall (x := (0:ℝ)) (r := C)).subset
    rintro _ ⟨z,rfl⟩
    simpa [mem_closedBall] using hf z
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hh T (T^[k] p)).add ih
    simpa only [Function.iterate_succ_apply',sub_add_sub_cancel,add_zero] using h

theorem commute (T : X → X) (f : X → ℝ) (p : X) (m n : ℕ) :
    avg T (fun y => avg T f m y) n p =
      (∑ k ∈ Finset.range m, avg T f n (T^[k] p))/m := by
  simp only [formula,← Finset.sum_div,← Function.iterate_add_apply]
  rw [Finset.sum_comm,div_right_comm]
  simp only [add_comm]

theorem smooth (hf : ∀ p, |f p| ≤ C) (p : X) (hm : n ≠ 0) :
    Tendsto (fun m => avg T (fun y => avg T f n y) m p-avg T f m p) atTop (𝓝 0) := by
  have he := (tendsto_finsetSum (Finset.range n)
    (fun k _ => translates (T := T) hf p k)).div_const (n:ℝ)
  simp only [Finset.sum_const_zero,zero_div] at he
  apply he.congr'
  filter_upwards with m
  rw [commute,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    sub_div,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm)]

end

end
end Tidal.Polarity
