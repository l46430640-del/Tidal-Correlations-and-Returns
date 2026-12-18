import Tidal.Spelling.Interior
import Tidal.Section.Volume

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {m N i : ℕ} {C : Set ℝ}

def window (m N : ℕ) (C : Set ℝ) := Ioo (1/((m:ℝ)+N)) (1/m) ∩ gaussMap ⁻¹' C

private def slice (m N : ℕ) (C : Set ℝ) (i : ℕ) := window m N C ∩ {x | digit x 0 = i+m}

private def unit (m i : ℕ) := 1/((i:ℝ)+m+1)

private theorem single (hm : 1 ≤ m) (hi : i < N) (C : Set ℝ) :
    ENNReal.ofReal ((unit m i-unit m (i+1))*phase.real C) ≤ volume (slice m N C i) := by
  have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let d := (i:ℝ)+m
  have hd : 0 < d := by unfold d; positivity
  have hu : 0 < unit m i-unit m (i+1) := by
    unfold unit
    push_cast
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hh : unit m i-unit m (i+1) ≤ 1/(d+1)^2 := by
    rw [show unit m i = 1/(d+1) by unfold d unit; ring,
      show unit m (i+1) = 1/(d+2) by unfold d unit; push_cast; ring]
    field_simp
    linarith
  have hf : ∀ x ∈ C ∩ Ioo (0:ℝ) 1, ∀ y ∈ C ∩ Ioo (0:ℝ) 1,
      (unit m i-unit m (i+1))*|x-y| ≤ |gaussInv d x-gaussInv d y| := by
    rintro x ⟨_,hx⟩ y ⟨_,hy⟩
    have hx' := hx.1
    have hy' := hy.1
    rw [show gaussInv d x-gaussInv d y = (y-x)/((d+x)*(d+y)) by
      unfold gaussInv; field_simp; ring,abs_div,
      abs_of_pos (by positivity : 0 < (d+x)*(d+y)),abs_sub_comm y,div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (hh.trans ?_) (abs_nonneg _)
    rw [← one_div,sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by linarith [hx.2]) (by linarith [hy.2]) (by positivity) (by positivity))
  rw [ENNReal.ofReal_mul hu.le,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    phase,Measure.restrict_apply' measurableSet_Ioo]
  refine (Section.length_lower hu hf).trans (measure_mono ?_)
  rintro _ ⟨x,⟨hx,hy⟩,rfl⟩
  have hx' := hy.1
  have hv : gaussMap (gaussInv d x) = x := by
    simpa only [Nat.cast_add,d] using
      gaussMap_gaussInv_nat hy (show 1 ≤ i+m by omega)
  refine ⟨⟨?_,show gaussMap (gaussInv d x) ∈ C by rwa [hv]⟩,?_⟩
  · unfold gaussInv
    exact ⟨one_div_lt_one_div_of_lt (by positivity) (by unfold d; linarith [hy.2]),
      one_div_lt_one_div_of_lt (by linarith) (by unfold d; linarith)⟩
  change ⌊1/(1/(d+x))⌋₊ = i+m
  rw [one_div_one_div,Nat.floor_eq_iff (by positivity),Nat.cast_add]
  unfold d
  constructor <;> linarith [hy.1,hy.2]

/-- The same telescoping estimate works for every block of digits
and every measurable selection of their common tails. -/
theorem window_size (hd : 1 ≤ m) (N : ℕ) (hc : MeasurableSet C) :
    (1/((m:ℝ)+1)-1/(m+N+1))*phase.real C ≤ phase.real (window m N C) := by
  have hd' : (1:ℝ) ≤ m := by exact_mod_cast hd
  have hm (i) : MeasurableSet (slice m N C i) :=
    (measurableSet_Ioo.inter (measurable_gaussMap hc)).inter ((mdigit 0) (measurableSet_singleton _))
  have hp : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (slice m N C) := by
    intro i _ j _ he
    apply disjoint_left.mpr
    rintro x ⟨_,hi⟩ ⟨_,hj⟩
    exact he (Nat.add_right_cancel (hi.symm.trans hj))
  have hb : volume (⋃ i ∈ Finset.range N, slice m N C i) ≤ phase (window m N C) := by
    rw [phase,Measure.restrict_apply' measurableSet_Ioo]
    refine measure_mono (iUnion₂_subset fun _ _ x hx => ?_)
    exact ⟨hx.1,lt_trans (by positivity) hx.1.1.1,
      hx.1.1.2.trans_le ((div_le_one (by linarith)).mpr hd')⟩
  rw [measure_biUnion_finset hp (fun i _ => hm i)] at hb
  have hv := (Finset.sum_le_sum (s := Finset.range N)
    (fun i hi => single hd (Finset.mem_range.mp hi) C)).trans hb
  have hu (i : ℕ) : 0 ≤ (unit m i-unit m (i+1))*phase.real C := by
    refine mul_nonneg (sub_nonneg.mpr ?_) measureReal_nonneg
    unfold unit
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hu i),← Finset.sum_mul,
    Finset.sum_range_sub' (unit m)] at hv
  refine (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg).trans
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _) |>.mp hv)
  exact le_of_eq (by simp [unit,add_comm (N:ℝ) (m:ℝ)])

end
end Tidal.Spelling
