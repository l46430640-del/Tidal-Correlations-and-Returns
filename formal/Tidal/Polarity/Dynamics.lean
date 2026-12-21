import Tidal.Entropy.Cylinders

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}

/-! The two polar geodesics advance alternately. The side of an era
entrance records the parity of the cumulative digit sum. -/

def side (b : Bool) (k : ℕ) : Bool := if k % 2 = 0 then b else !b

theorem side_add (b : Bool) (k m : ℕ) : side b (k+m) = side (side b k) m := by
  unfold side
  split_ifs <;> first | rfl | exact Bool.not_not _ | exact (Bool.not_not _).symm | omega

theorem side_zero (b : Bool) : side b 0 = b := rfl
theorem side_one (b : Bool) : side b 1 = !b := rfl

def step (p : Bool × ℝ) := (side p.1 (digit p.2 0),gaussMap p.2)
def offset (x : ℝ) (i : ℕ) := ∑ k ∈ Finset.range i, digit x k

theorem iteration (b : Bool) (x : ℝ) (i : ℕ) :
    step^[i] (b,x) = (side b (offset x i),gaussMap^[i] x) := by
  induction i with
  | zero => simp [offset,side_zero]
  | succ i hi =>
    rw [Function.iterate_succ_apply',hi,Function.iterate_succ_apply',step,
      offset,offset,Finset.sum_range_succ,side_add]
    rfl

theorem meas : Measurable step := by
  have h : Measurable fun p : Bool × ℕ => side p.1 p.2 := measurable_of_countable _
  exact (h.comp (measurable_fst.prodMk ((mdigit 0).comp measurable_snd))).prodMk
    (measurePreserving_gaussMap.measurable.comp measurable_snd)

def sheet (E : Set (Bool × ℝ)) (b : Bool) := Prod.mk b ⁻¹' E
theorem msheet (he : MeasurableSet E) (b : Bool) : MeasurableSet (sheet E b) :=
  measurable_prodMk_left he

def law : Measure (Bool × ℝ) := (2:ℝ≥0∞)⁻¹ •
  (gaussMeasure.map (Prod.mk false)+gaussMeasure.map (Prod.mk true))

theorem value (he : MeasurableSet E) :
    law E = (2:ℝ≥0∞)⁻¹*(gaussMeasure (sheet E false)+gaussMeasure (sheet E true)) := by
  rw [law,Measure.smul_apply,Measure.add_apply,Measure.map_apply measurable_prodMk_left he,
    Measure.map_apply measurable_prodMk_left he]
  rfl

instance probability : IsProbabilityMeasure law := by
  constructor
  rw [value MeasurableSet.univ]
  simp [sheet,one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem preserves : MeasurePreserving step law law := by
  refine ⟨meas,Measure.ext fun E he => ?_⟩
  have hp := meas he
  have ha : sheet (step ⁻¹' E) false ∪ sheet (step ⁻¹' E) true =
      gaussMap ⁻¹' (sheet E false ∪ sheet E true) := by
    ext x
    simp only [sheet,mem_preimage,mem_union,step,side]
    split <;> simp [or_comm]
  have hb : sheet (step ⁻¹' E) false ∩ sheet (step ⁻¹' E) true =
      gaussMap ⁻¹' (sheet E false ∩ sheet E true) := by
    ext x
    simp only [sheet,mem_preimage,mem_inter_iff,step,side]
    split <;> simp [and_comm]
  rw [Measure.map_apply meas he,value hp,value he,
    ← measure_union_add_inter _ (msheet hp true),ha,hb,
    measurePreserving_gaussMap.measure_preimage ((msheet he _).union (msheet he _)).nullMeasurableSet,
    measurePreserving_gaussMap.measure_preimage ((msheet he _).inter (msheet he _)).nullMeasurableSet,
    measure_union_add_inter _ (msheet he true)]

end
end Tidal.Polarity
