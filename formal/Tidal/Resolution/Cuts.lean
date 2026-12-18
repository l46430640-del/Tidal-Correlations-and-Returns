import Tidal.Science.Logbook

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open Deviation (bit median Agree)
open Letter (bits)
open Crossover (size size_pos log_size_pos First)
open scoped Classical ENNReal

variable {x y z r t C : ℝ}

def near (x t : ℝ) := Icc (x-t) (x+t)

/-- All reciprocal cuts beyond 1/r are treated as one interval. -/
def danger (r t : ℝ) :=
  (Icc 0 (r+t) ∪ near median t) ∪
    ⋃ j ∈ Finset.range (⌊1/r⌋₊+1), near (1/j) t

theorem danger_meas (r t : ℝ) : MeasurableSet (danger r t) :=
  (measurableSet_Icc.union measurableSet_Icc).union
    (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_Icc)

theorem cross (hx : 0 < x) (hy : 0 < y) (hd : digit x 0 < digit y 0) :
    ∃ j : ℕ, 0 < j ∧ y ≤ 1/j ∧ 1/j < x := by
  let j := digit x 0+1
  have hp : 0 < (j:ℝ) := by unfold j; positivity
  have hu : (j:ℝ) ≤ 1/y := (Nat.cast_le.mpr (show j ≤ digit y 0 from hd)).trans
    (Nat.floor_le (one_div_pos.mpr hy).le)
  have hv : 1/x < j := (Nat.floor_lt (one_div_pos.mpr hx).le).mp (Nat.lt_succ_self _)
  rw [le_div_iff₀ hy] at hu
  rw [div_lt_iff₀ hx] at hv
  exact ⟨j,by unfold j; omega,(le_div_iff₀ hp).mpr (by rwa [mul_comm]),(div_lt_iff₀ hp).mpr
    (by rwa [mul_comm])⟩

theorem caught (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (ht : |x-y| ≤ t)
    (hd : bit x ≠ bit y ∨ digit x 0 ≠ digit y 0) : x ∈ danger r t := by
  have h := abs_le.mp ht
  rcases hd with hb|hd
  · apply Or.inl
    right
    simp only [bit,ne_eq,decide_eq_decide] at hb
    by_cases ha : x < median
    · have he : ¬y < median := fun hy => hb (iff_of_true ha hy)
      exact ⟨by linarith only [h.1,he],by linarith only [h.1,h.2,ha]⟩
    have he : y < median := by_contra fun hy => hb (iff_of_false ha hy)
    exact ⟨by linarith only [h.1,h.2,ha],by linarith only [h.2,he]⟩
  have h' : ∃ j : ℕ, 0 < j ∧ |x-1/j| ≤ t := by
    rcases hd.lt_or_gt with hl|hl
    · obtain ⟨j,hj,h₁,h₂⟩ := cross hx hy hl
      exact ⟨j,hj,abs_le.mpr (by constructor <;> linarith)⟩
    obtain ⟨j,hj,h₁,h₂⟩ := cross hy hx hl
    exact ⟨j,hj,abs_le.mpr (by constructor <;> linarith)⟩
  obtain ⟨j,hj,he⟩ := h'
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  rcases le_or_gt j ⌊1/r⌋₊ with hlt|hlt
  · exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),by
      exact ⟨by linarith,by linarith⟩⟩)
  have hm := (Nat.floor_lt (one_div_pos.mpr hr).le).mp hlt
  rw [div_lt_iff₀ hr] at hm
  have hu : 1/(j:ℝ) < r := (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  exact .inl (.inl ⟨hx.le,by linarith⟩)

theorem width (hC : 0 ≤ C) (hr : 0 < r) (hs : r ≤ 1) :
    volume (danger r (C*r^2)) ≤ ENNReal.ofReal ((1+7*C)*r) := by
  let t := C*r^2
  let N := ⌊1/r⌋₊+1
  have ht : 0 ≤ t := by unfold t; positivity
  have hm (x : ℝ) : volume (near x t) = ENNReal.ofReal (2*t) := by
    rw [near,Real.volume_Icc,show x+t-(x-t)=2*t by ring]
  have hn : (N:ℝ)*r ≤ 2 := by
    have hv := mul_le_mul_of_nonneg_right (Nat.floor_le (one_div_pos.mpr hr).le) hr.le
    rw [div_mul_cancel₀ _ hr.ne'] at hv
    unfold N
    push_cast
    linarith
  have h₁ : t ≤ C*r := by
    unfold t
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC
  have h₂ := mul_le_mul_of_nonneg_right hn (mul_nonneg hC hr.le)
  change volume (danger r t) ≤ _
  unfold danger
  refine (measure_union_le _ _).trans (le_trans
    (add_le_add (measure_union_le _ _) (measure_biUnion_finset_le _ _)) ?_)
  simp only [hm,Real.volume_Icc,sub_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change _ + (N:ℝ≥0∞)*_ ≤ _
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity)
      (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold t at *
  linarith only [h₁,h₂]

end
end Tidal.Resolution
