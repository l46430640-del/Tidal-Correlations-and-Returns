import Tidal.Spelling.Step
import Tidal.Section.Volume

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

open Alternation (squares)

variable {V : Set ℝ} {d b p : ℝ}

/-- Inverse digits, with the possible reflection supplied by a preceding one. -/
def inverse (a : Bool) (d t : ℝ) := if a then 1-1/(d+t) else 1/(d+t)

theorem single_area (a : Bool) (hb : 0 < b) (hv : ∀ t ∈ V, b ≤ d+t) :
    volume (inverse a d '' V) ≤ ENNReal.ofReal (1/b^2) * volume V := by
  refine Section.length_upper (by positivity) ?_
  intro x hx y hy
  have hx' := hb.trans_le (hv x hx)
  have hy' := hb.trans_le (hv y hy)
  have ha : |inverse a d x-inverse a d y| = |1/(d+x)-1/(d+y)| := by
    cases a <;> simp [inverse,abs_sub_comm]
  rw [ha,show 1/(d+x)-1/(d+y) = (y-x)/((d+x)*(d+y)) by field_simp; ring,
    abs_div,abs_of_pos (mul_pos hx' hy'),abs_sub_comm y,div_eq_inv_mul,one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hb)
    (by rw [sq]; exact mul_le_mul (hv x hx) (hv y hy) hb.le hx'.le)) (abs_nonneg _)

private def row (a : Bool) (d : ℝ) (V : Set ℝ) := ⋃ i : ℕ, inverse a (d+i) '' V

private theorem row_size (a : Bool) (hb : 1 ≤ b) (hv : ∀ t ∈ V, b ≤ d+t) :
    volume (row a d V) ≤ ENNReal.ofReal (squares b) * volume V := by
  have hp : 0 < b := by linarith
  have hi (i : ℕ) : volume (inverse a (d+i) '' V) ≤ ENNReal.ofReal (1/(b+i)^2) * volume V :=
    single_area a (by positivity) fun t ht => by linarith only [hv t ht]
  refine ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hi)).trans_eq ?_
  have hs := Alternation.squares_sum hb
  rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable,
    hs.tsum_eq]

def strip (a : Bool) (p b : ℝ) (V : Set ℝ) :=
  {x | ∃ t ∈ V ∩ Ioo (0:ℝ) 1, ∃ d : ℕ, b ≤ d+t ∧ inverse a (d+p) t = x}

/-- Start at any real cutoff, not just an integer. Split the tail at
its fractional part; each half sees one branch per unit interval. -/
theorem strip_size (a : Bool) (V : Set ℝ) (hp : 0 ≤ p) (hb : 1 ≤ b) :
    volume (strip a p b V) ≤ ENNReal.ofReal (squares (b+p)) * phase V := by
  let m := ⌊b⌋₊
  let S := V ∩ Ioo (0:ℝ) 1
  let A := Ici (b-m)
  have h₁ : (m:ℝ) ≤ b := Nat.floor_le (by linarith)
  have h₂ : b < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have he : strip a p b V ⊆ row a (m+p) (S ∩ A) ∪ row a (m+1+p) (S \ A) := by
    rintro _ ⟨t,ht,d,hd,rfl⟩
    have hi : m ≤ d := by
      by_contra! hh
      have : (d:ℝ)+1 ≤ m := by exact_mod_cast hh
      linarith only [this,ht.2.2,h₁,hd]
    by_cases hg : t ∈ A
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      exact .inl (mem_iUnion.mpr ⟨i,t,⟨ht,hg⟩,by rw [Nat.cast_add,add_right_comm]⟩)
    have hi' : m+1 ≤ d := hi.lt_of_ne (by
      rintro rfl
      exact hg (sub_le_iff_le_add'.mpr hd))
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi'
    exact .inr (mem_iUnion.mpr ⟨i,t,⟨ht,hg⟩,by rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,
      add_right_comm _ p]⟩)
  have hb' : 1 ≤ b+p := by linarith
  refine (measure_mono he).trans ((measure_union_le ..).trans ((add_le_add
    (row_size a hb' ?_) (row_size a hb' ?_)).trans_eq ?_))
  · rintro t ⟨_,ht⟩
    have : b-m ≤ t := ht
    linarith
  · rintro t ⟨ht,_⟩
    linarith only [ht.2.1,h₂]
  rw [← mul_add,measure_inter_add_sdiff S (measurableSet_Ici (a := b-m)),phase,
    Measure.restrict_apply' measurableSet_Ioo]

end
end Tidal.Spelling
