import Tidal.Cluster.Fork
import Tidal.Resolution.Cuts

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y r t : ℝ}

open Resolution (danger near)

def extra (t r : ℝ) :=
  ⋃ j ∈ Finset.range (⌊1/r⌋₊+1), near (1/(j+t)) (r^2)

/-- At the last digit we retain the next bit and just the information
whether the next digit is two. These require only three extra cuts. -/
def cuts (r : ℝ) := danger r (r^2) ∪ extra median r ∪ extra (1/3) r ∪ extra (1/2) r

def flag (x : ℝ) := (bit x, decide (1/3 < x ∧ x ≤ 1/2))
def preview (x : ℝ) := flag (1/x - digit x 0)

theorem flag_eq (hx : Point x) :
    flag x = (bit x,decide (digit x 0 = 2)) := by
  have hp := hx.1.1
  have h : digit x 0 = 2 ↔ 1/3 < x ∧ x ≤ 1/2 := by
    change ⌊1/x⌋₊ = 2 ↔ _
    rw [Nat.floor_eq_iff (by positivity),Nat.cast_ofNat,le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp only [flag,h]

theorem preview_eq (hx : Point x) : preview x = flag (gaussMap x) := by
  have he : 1/x = digit x 0 + gaussMap x := hx.reciprocal 0
  rw [preview,he,add_sub_cancel_left]

theorem cuts_meas (r : ℝ) : MeasurableSet (cuts r) := by
  have h (t : ℝ) : MeasurableSet (extra t r) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_Icc
  exact (((Resolution.danger_meas ..).union (h _)).union (h _)).union (h _)

theorem cost (t : ℝ) (hr : 0 < r) (hs : r ≤ 1) :
    volume (extra t r) ≤ ENNReal.ofReal (4*r) := by
  let d := ⌊1/r⌋₊+1
  have hn : (d:ℝ)*r ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le (one_div_pos.mpr hr).le) hr.le
    rw [div_mul_cancel₀ _ hr.ne'] at h
    unfold d
    push_cast
    linarith
  have hm (x : ℝ) : volume (near x (r^2)) = ENNReal.ofReal (2*r^2) := by
    rw [near,Real.volume_Icc,show x+r^2-(x-r^2) = 2*r^2 by ring]
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [hm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (d:ℝ≥0∞)*_ ≤ _
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right hn hr.le])

theorem width (hr : 0 < r) (hs : r ≤ 1) :
    phase (cuts r) ≤ ENNReal.ofReal (20*r) := by
  have h : volume (danger r (r^2)) ≤ ENNReal.ofReal (8*r) := by
    simpa only [one_mul,mul_one,show (1:ℝ)+7 = 8 by norm_num] using Resolution.width (by norm_num : (0:ℝ) ≤ 1) hr hs
  refine (Measure.restrict_le_self (μ := volume) (s := Ioo 0 1) _).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add h (cost _ hr hs))) (cost _ hr hs)))
    (cost _ hr hs)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem at_cut (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (hr : 0 < r) (ha : r ≤ x) (hd : digit x 0 = digit y 0)
    (hz : |x-y| ≤ r^2) (he : x ∉ extra t r) :
    (1/x - digit x 0 < t ↔ 1/y - digit y 0 < t) ∧
    (1/x - digit x 0 ≤ t ↔ 1/y - digit y 0 ≤ t) := by
  have hn : digit x 0 < ⌊1/r⌋₊+1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (one_div_le_one_div_of_le hr ha))
  have hw : x ∉ near (1/(digit x 0+t)) (r^2) :=
    fun h => he (mem_iUnion₂.mpr ⟨_,Finset.mem_range.mpr hn,h⟩)
  have hp : 0 < t + (digit x 0:ℝ) := by positivity
  rw [← hd,sub_lt_iff_lt_add,sub_lt_iff_lt_add,sub_le_iff_le_add,sub_le_iff_le_add,
    div_lt_iff₀ hx,div_lt_iff₀ hy,div_le_iff₀ hx,div_le_iff₀ hy,
    ← div_lt_iff₀' hp,← div_lt_iff₀' hp,← div_le_iff₀' hp,← div_le_iff₀' hp,add_comm t]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  simp only [near,mem_Icc,not_and_or,not_le] at hw
  rcases hw with hh|hh <;> constructor <;> constructor <;> intro <;> linarith

theorem safe (hx : Point x) (hr : 0 < r) (he : x ∉ cuts r) (hz : |x-y| ≤ r^2) :
    y ∈ Ioo (0:ℝ) 1 ∧ bit y = bit x ∧ digit y 0 = digit x 0 ∧ preview y = flag (gaussMap x) := by
  simp only [cuts,mem_union,not_or] at he
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := he
  have hl : r+r^2 < x := lt_of_not_ge fun h => ha (.inl (.inl ⟨hx.1.1.le,h⟩))
  have hs : r ≤ 1 := by linarith [hx.1.2,sq_nonneg r]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  have hy : 0 < y := by linarith
  have hu : y < 1 := by
    by_contra! h
    have hn : 1 < ⌊1/r⌋₊+1 :=
      Nat.lt_succ_of_le (Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ hr]; linarith))
    refine ha (.inr (mem_iUnion₂.mpr ⟨1,Finset.mem_range.mpr hn,?_⟩))
    rw [Nat.cast_one,div_one]
    constructor <;> linarith [hx.1.2,sq_nonneg r]
  have hq := not_or.mp (fun h => ha (Resolution.caught hx.1.1 hy hr hz h))
  have hf := not_ne_iff.mp hq.2
  have hg := at_cut hx.1.1 hy (r := r) (by positivity : (0:ℝ)<1/3) hr
    (by linarith [sq_nonneg r]) hf hz hc
  have hg' := at_cut hx.1.1 hy (by positivity : (0:ℝ)<1/2) hr
    (by linarith [sq_nonneg r]) hf hz hd
  have hm := at_cut hx.1.1 hy Fluctuation.mark.1 hr (by linarith [sq_nonneg r]) hf hz hb
  refine ⟨⟨hy,hu⟩,(not_ne_iff.mp hq.1).symm,hf.symm,?_⟩
  rw [← preview_eq hx]
  have hw := not_congr hg.2
  rw [not_le,not_le] at hw
  simp only [preview,flag,bit,hm.1,hg'.2,hw]

end
end Tidal.Deadline
