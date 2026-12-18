import Tidal.Alternation.Optimal

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

variable {A : Set ℝ}

theorem length (ha : MeasurableSet A) : score 0 A = phase.real A / (2*log 2) := by
  rw [score,← integral_indicator ha]
  have hm := measurable_gaussWeight.ennreal_ofReal
  rw [γ,gaussMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, A.indicator (fun _ => 1/(2*log 2)) x ∂phase := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [ENNReal.toReal_ofReal (gaussWeight_pos hx.1.le).le,smul_eq_mul]
      by_cases hv : x ∈ A
      · have := hx.1
        have := log_two_pos
        rw [indicator_of_mem hv,indicator_of_mem hv,gaussWeight,kernel]
        field_simp
        ring
      simp [hv]
    _ = _ := by rw [integral_indicator ha,setIntegral_const,smul_eq_mul]; ring

private def saving (y : ℝ) := y^2-y/4

private def gain0 (y : ℝ) := 1-1/(1+y)^2-1/(2+y)^2

private theorem leading {x : ℝ} (hx : x ∈ J) :
    push true (push false (kernel 0)) x ≤ push true (kernel 0) x := by
  have ht : (0:ℝ) ∈ I := by simp [I]
  have hh := (tail_pair hx).2.1
  have hn : 0 ≤ saving (branch (firstYes x) x) := by unfold saving; nlinarith
  apply sub_nonneg.mp
  refine (mul_nonneg (show 0 ≤ (1+x)/2 by linarith [hx.1]) hn).trans
    (telescope (H := gain0) (pushed (test ht) false) (test ht) hx
      (by unfold saving; fun_prop) (by norm_num [saving]) ?_ ?_)
  · intro y hy hb
    have he : y < median := of_decide_eq_true hb
    rw [zeros hy,if_pos he.le,transport ht (Ioo_subset_Icc_self hy),
      transport ht (Ioo_subset_Icc_self hy)]
    norm_num [kernel,gain0]
    exact le_of_eq (by ring)
  intro j
  have he : branch (j+1) x = branch j x/(1+branch j x) := by
    have := hx.1
    unfold branch gaussInv
    push_cast
    field_simp
    ring
  rw [he]
  generalize hy : branch j x = y
  have hp : 0 < y := hy ▸ (branch_open hx j).1
  unfold saving gain0
  field_simp
  nlinarith [show 0 ≤ y^4 by positivity]

theorem trim (ha : MeasurableSet A) :
    score 0 (prepend false (prepend true A)) ≤ score 0 (prepend true A) := by
  have ht := test (by simp [I] : (0:ℝ) ∈ I)
  rw [score,score,move ht _ (measurable _ ha),move (pushed ht false) _ ha,move ht _ ha]
  refine integral_mono_ae (pushed (pushed ht false) true).integrable.integrableOn
    (pushed ht true).integrable.integrableOn ?_
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
  exact leading hx

theorem maximal (u : ℕ → Bool) (n : ℕ) :
    phase.real (spell u n) ≤ phase.real (stroke (Spelling.tally u n)) := by
  cases n with
  | zero => exact measureReal_mono (subset_univ _)
  | succ n =>
    let k := Spelling.tally (fun i => u (i+1)) n
    have he : Spelling.tally u (n+1) = (if u 0 then 1 else 0)+k := by
      simp only [k,Spelling.tally,Finset.sum_range_succ',add_comm]
    rw [← div_le_div_iff_of_pos_right (by positivity : 0 < 2*log 2),
      ← length (Fresh.measurable_spell _ _),← length (stroke_meas _)]
    refine (best u n 0 (by simp [I])).trans ?_
    rw [he]
    change score 0 (front (u 0) k) ≤ _
    cases u 0
    · simp only [front,Bool.false_eq_true,if_false,zero_add]
      cases k with
      | zero => exact Below.mono (subset_univ _) _ (by simp [I])
      | succ k =>
        rw [stroke,Fresh.cons]
        exact trim (Fresh.measurable_spell _ _)
    rw [if_pos rfl,Nat.one_add]
    exact le_rfl

end
end Tidal.Alternation
