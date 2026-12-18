import Tidal.Subsequence.Population
import Tidal.Subsequence.Odds
import Tidal.Science.Decimals

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing Fluctuation
open Deviation (Pair bit mbit invariant median)
open scoped ENNReal Classical

theorem repeat_chance (A : Set ℝ) (ha : MeasurableSet A) (b : Bool)
    (hs : ∀ x y, Alike x y → (x ∈ A ↔ y ∈ A)) :
    7/20 * γ.real A ≤ γ.real {x | bit x = b ∧ gaussMap x ∈ A} := by
  let f := A.indicator fun _ => (1:ℝ)
  have hm : Measurable f := measurable_const.indicator ha
  have hu (x : ℝ) : f x ∈ I := by by_cases hx : x ∈ A <;> simp [f,hx,I]
  have he (x : ℝ) : flag b x * f (gaussMap x) =
      {x | bit x = b ∧ gaussMap x ∈ A}.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : gaussMap x ∈ A <;> simp [flag,f,indicator,hx]
  have hh : MeasurableSet {x | bit x = b ∧ gaussMap x ∈ A} :=
    (measurableSet_eq_fun mbit measurable_const).inter (measurable_gaussMap ha)
  have hc : Consistent f := by
    intro x y h
    simp [f,indicator,hs x y h]
  have hl := integral_mono ((bounded (μ := γ) hm hu).const_mul (7/20:ℝ))
    (bounded ((m_odds b).mul hm) (fun y => show odds b y * f y ∈ I from
      ⟨mul_nonneg (odds_mem _ _).1 (hu y).1,mul_le_one₀ (odds_mem _ _).2 (hu y).1 (hu y).2⟩))
    fun y => mul_le_mul_of_nonneg_right (odds_bounds b y).1 (hu y).1
  simp only [Pi.mul_apply] at hl
  rw [integral_const_mul,← given_bits b hm hu hc] at hl
  simp_rw [he] at hl
  unfold f at hl
  rwa [integral_indicator hh,setIntegral_const,smul_eq_mul,mul_one,
    integral_indicator ha,setIntegral_const,smul_eq_mul,mul_one] at hl

theorem freq_step (k : ℕ) : 7/20 * freq k ≤ freq (k+1) := by
  let A := fun b : Bool => {x | bit x = b ∧ crest k x}
  let B := fun b : Bool => {x | bit x = b ∧ gaussMap x ∈ A b}
  have hm (b) : MeasurableSet (A b) :=
    (measurableSet_eq_fun mbit measurable_const).inter (m_crest k)
  have hn (b) : MeasurableSet (B b) :=
    (measurableSet_eq_fun mbit measurable_const).inter (measurable_gaussMap (hm b))
  have hu : {x | crest k x} = A true ∪ A false := by
    ext x
    cases h : bit x <;> simp [A,h]
  have hv : {x | crest (k+1) x} = B true ∪ B false := by
    ext x
    cases h : bit x <;> cases hx : bit (gaussMap x) <;> simp only [crest,A,B,mem_union,
      mem_ofPred_eq,h,hx] <;> simp
  have hd : Disjoint (A true) (A false) := disjoint_left.mpr fun _ a b =>
    Bool.noConfusion (a.1.symm.trans b.1)
  have he : Disjoint (B true) (B false) := disjoint_left.mpr fun _ a b =>
    Bool.noConfusion (a.1.symm.trans b.1)
  rw [freq,freq,hu,hv,measureReal_union hd (hm _),measureReal_union he (hn _),mul_add]
  have hs (b : Bool) (x y) (h : Alike x y) : x ∈ A b ↔ y ∈ A b := by
    cases k <;> simp [A,crest,h.1,h.2]
  exact add_le_add (repeat_chance _ (hm _) _ (hs _)) (repeat_chance _ (hm _) _ (hs _))

theorem turns : freq 0 = 1-2*Ranks.memory := by
  let A := cell true
  let B := gaussMap ⁻¹' A
  have hm : MeasurableSet A := measurable_cell _
  have hn : MeasurableSet B := measurable_gaussMap hm
  have he : Ranks.ones = A ∩ B := by rfl
  have hi : MeasurableSet Ranks.ones := he ▸ hm.inter hn
  have hu : {x | crest 0 x} = (A \ Ranks.ones) ∪ (B \ Ranks.ones) := by
    ext x
    simp only [crest,bit,A,B,cell,Deviation.median,Ranks.ones,mem_ofPred_eq,mem_union,
      Set.mem_sdiff,mem_preimage,mem_Iio]
    by_cases hx : x < √2-1 <;> by_cases hy : gaussMap x < √2-1 <;> simp [hx,hy]
  have hd : Disjoint (A \ Ranks.ones) (B \ Ranks.ones) := disjoint_left.mpr fun _ a b =>
    a.2 (show _ ∈ A ∩ B from ⟨a.1,b.1⟩)
  have hx : γ.real A = 1/2 := fair true
  have hy : γ.real B = 1/2 := by
    rw [measureReal_def,show B = gaussMap ⁻¹' A from rfl,
      measurePreserving_gaussMap.measure_preimage hm.nullMeasurableSet]
    exact hx
  rw [freq,hu,measureReal_union hd (hn.diff hi),measureReal_sdiff (by rw [he]; exact inter_subset_left) hi,
    measureReal_sdiff (by rw [he]; exact inter_subset_right) hi,hx,hy,Ranks.ones_probability]
  ring

theorem run_bound : price ≤ 1-400/351*freq 0 := by
  have hl (k : ℕ) : (7/20:ℝ)^k * freq 0 ≤ freq k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (freq_step k)
  have hs := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 49/400)
    (by norm_num)).mul_right (freq 0)).tendsto_sum_nat
  have ht : (1-49/400:ℝ)⁻¹ * freq 0 ≤ 1-price := by
    apply le_of_tendsto hs
    refine .of_forall fun r => le_trans ?_ (dual_count r fun k => (7/20)^k)
    apply Finset.sum_le_sum
    intro k _
    rw [show (49/400:ℝ) = (7/20)^2 by norm_num,pow_right_comm]
    linarith only [mul_le_mul_of_nonneg_left (hl k) (show 0 ≤ (7/20:ℝ)^k by positivity)]
  linarith

theorem two_sevenths : price < 2/7 := by
  linarith only [turns,run_bound,Letter.memory_decimal.2]

end
end Tidal.Subsequence
