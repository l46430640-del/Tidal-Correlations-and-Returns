import Tidal.Alternation.Tail
import Tidal.Fresh.Letters

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

/-- Gauss measure times this test is the initial phase density for a
fixed continued-fraction past, up to a constant. -/
def kernel (t x : ℝ) := (1+x)/2/(1+t*x)^2

def push (b : Bool) (f : ℝ → ℝ) := P (fun x => flag b x * f x)

def prepend (b : Bool) (A : Set ℝ) := {x | bit x = b ∧ gaussMap x ∈ A}

def score (t : ℝ) (A : Set ℝ) := ∫ x in A, kernel t x ∂γ

variable {t x : ℝ} {f : ℝ → ℝ} {A : Set ℝ}

theorem test (ht : t ∈ I) : Test (kernel t) := by
  unfold kernel
  refine ⟨by fun_prop,fun x hx => ?_⟩
  have := ht.1
  have := hx.1
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact (show (1+x)/2 ≤ 1 by linarith [hx.2]).trans
    (one_le_pow₀ (by nlinarith [mul_nonneg ht.1 hx.1]))

theorem marked (hf : Test f) (b : Bool) : Test (fun y => flag b y * f y) := by
  refine ⟨(flag_test b).meas.mul hf.meas,fun y hy => ?_⟩
  unfold flag
  split
  · simpa using hf.unit hy
  simp [I]

theorem pushed (hf : Test f) (b : Bool) : Test (push b f) := (marked hf b).image

theorem measurable (b : Bool) (h : MeasurableSet A) : MeasurableSet (prepend b A) :=
  (measurableSet_eq_fun mbit measurable_const).inter (measurable_gaussMap h)

theorem move (hf : Test f) (b : Bool) (ha : MeasurableSet A) :
    ∫ x in prepend b A, f x ∂γ = ∫ x in A, push b f x ∂γ := by
  have hb : MeasurableSet {x | bit x = b} := measurableSet_eq_fun mbit measurable_const
  have he : (fun y => flag b y * f y) = {x | bit x = b}.indicator f := by
    ext y
    simp [flag,indicator,ite_mul]
  rw [push,← dual (marked hf b) ha,he,setIntegral_indicator hb,inter_comm]
  rfl

theorem transport (ht : t ∈ I) (hx : x ∈ I) (j : ℕ) :
    weight j x * kernel t (branch j x) = (1+x)/2 / (j+1+x+t)^2 := by
  have := hx.1
  have := ht.1
  rw [formula hx]
  unfold kernel branch gaussInv
  field_simp
  ring

theorem ones (ht : t ∈ I) (hx : x ∈ J) :
    push true (kernel t) x = (1+x)/2 * squares (firstYes x+1+x+t) := by
  let k := firstYes x
  let g := fun j => weight j x * (flag true (branch j x) * kernel t (branch j x))
  have h0 : ∑ j ∈ Finset.range k, g j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hn : ¬ firstYes x ≤ j := (Finset.mem_range.mp hj).not_ge
    simp [g,flag,yes_branch hx,hn]
  have h1 : HasSum (fun i => g (i+k)) ((1+x)/2 * squares (k+1+x+t)) := by
    have hp : 1 ≤ (k:ℝ)+1+x+t := by linarith [hx.1,ht.1,Nat.cast_nonneg (α := ℝ) k]
    convert! ((squares_sum hp).mul_left ((1+x)/2)) using 1
    ext i
    have hi : firstYes x ≤ i+k := Nat.le_add_left ..
    simp only [g,flag,yes_branch hx,hi,if_true,one_mul,transport ht (Ioo_subset_Icc_self hx)]
    push_cast
    ring
  apply ((marked (test ht) true).sum (Ioo_subset_Icc_self hx)).unique
  simpa only [h0,zero_add] using h1.sum_range_add

theorem zeros (hx : x ∈ J) (f : ℝ → ℝ) :
    push false f x = weight 0 x * f (branch 0 x) +
      if x ≤ median then weight 1 x * f (branch 1 x) else 0 :=
  (first_two hx f).tsum_eq

end
end Tidal.Alternation
