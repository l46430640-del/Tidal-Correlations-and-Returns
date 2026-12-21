import Tidal.Balance.Slice

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (threshold)

/-- Two elementary closure properties of the risk sets. Conditioning
on the first digit, or on the first two when both bits are one, leaves
the same test on the rest of the phase. -/
def Shape (S : Set ℝ) :=
  ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
    S = prepend true A ∧ A ∩ color true = prepend true B

variable {v : ℕ → Bool} {A S : Set ℝ} {r : ℝ}

theorem shaped (f : ℝ → ℝ) (h : v 0 = true) (n : ℕ) (a b : Bool) :
    Shape (loss f v (n+1) a b) := by
  let q := cut f v (n+1)
  let A := post (shift v) n (risk q a b)
  have hm : MeasurableSet A := post_meas _ _ (risk_meas ..)
  have he : loss f v (n+1) a b = prepend true A := by rw [loss,post_cons,h]
  suffices ∃ B, MeasurableSet B ∧ A ∩ color true = prepend true B by
    obtain ⟨B,hB,hh⟩ := this
    exact ⟨A,B,hm,hB,he,hh⟩
  have hj : A ∩ color true = ∅ → ∃ B, MeasurableSet B ∧ A ∩ color true = prepend true B :=
    fun ht => ⟨∅,MeasurableSet.empty,by rw [ht]; ext; simp [prepend]⟩
  cases n with
  | zero =>
    dsimp only [A] at *
    rw [post_zero] at hj ⊢
    cases a
    · apply hj
      exact eq_empty_of_forall_notMem fun x hx =>
        Bool.false_ne_true ((show bit x = false from hx.1.1).symm.trans hx.2)
    exact ⟨univ,MeasurableSet.univ,by
      rw [inter_eq_self_of_subset_right (show color true ⊆ risk q true b from fun _ ht => Or.inl ht)]
      ext
      simp [prepend,color]⟩
  | succ n =>
    by_cases hn : shift v 0 = true
    · refine ⟨post (shift (shift v)) n (risk q a b),post_meas _ _ (risk_meas ..),?_⟩
      unfold A
      rw [post_cons,hn]
      exact inter_eq_self_of_subset_left (fun _ ht => ht.1)
    apply hj
    exact eq_empty_of_forall_notMem fun x hx =>
      hn (((head (shift v) (by omega : 0 < n+1) _ x hx.1).symm).trans hx.2)

theorem small_density (hA : MeasurableSet A) :
    phase.real (prepend true A) ≤ 0.52*phase.real A := by
  rw [← load_flat,transfer flat_law hA]
  apply flat_law.lift.upper hA
  intro x hx _
  rw [lift_flat]
  have h := squares_anti (by norm_num : (1:ℝ) ≤ 2.4142) (start_range hx).1
  have hv := (bounds (by norm_num : (2:ℝ) ≤ 2.4142)).2
  norm_num [approx] at hv
  linarith

theorem low_flat (hA : MeasurableSet A) (hr : 0 ≤ r) (ht : r ≤ median) :
    r/(1+r)*phase.real A ≤ phase.real (prepend true A ∩ Iio r) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [measureReal_nonneg]
  have he := low_mass (by simp [I] : (0:ℝ) ∈ I) hA h
    (by linarith [threshold.1.2])
  rwa [ray_zero,slice_zero,load_flat] at he

theorem dispersed (hA : MeasurableSet A) (hr : 0 ≤ r) (ht : r ≤ median) :
    r*phase.real (prepend true A) ≤ phase.real (prepend true A ∩ Iio r) := by
  have hh : 0.52 ≤ 1/(1+r) := (le_div_iff₀ (by positivity)).mpr (by linarith [threshold.1.2])
  refine le_trans ?_ (low_flat hA hr ht)
  rw [div_eq_mul_one_div r,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((small_density hA).trans
    (mul_le_mul_of_nonneg_right hh measureReal_nonneg)) hr

theorem high_flat (hA : MeasurableSet A) (hr : 0 ≤ r) (ht : r ≤ median) :
    phase.real (prepend true A ∩ Ici r) ≤ (1-r)*phase.real (prepend true A) := by
  have he := flat_law.union (A := prepend true A ∩ Ici r)
    ((measurable true hA).inter (show MeasurableSet (Iio r) from measurableSet_Iio))
    (disjoint_left.mpr (fun x hi hj => (show x < r from hj.2).not_ge hi.2))
  rw [← inter_union_distrib_left,Ici_union_Iio,inter_univ,load_flat,load_flat,load_flat] at he
  linarith only [he,dispersed hA hr ht]

end
end Tidal.Balance
