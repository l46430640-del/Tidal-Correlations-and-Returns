import Tidal.Balance.Measure

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

variable {f : ℝ → ℝ} {A : Set ℝ} {d : ℝ}

/-- The leftmost threshold in the continuation coordinate. Even
when the distribution has a gap, the threshold is unambiguous. -/
def quota (f : ℝ → ℝ) (A : Set ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  sInf {z ∈ Icc (0:ℝ) 1 | load f (A ∩ gaussMap^[n] ⁻¹' Iio z) = d}

theorem off (n : ℕ) (z : ℝ) : ∀ᵐ x ∂phase, gaussMap^[n] x ≠ z :=
  volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
    ((measurePreserving_gaussMap.iterate n).quasiMeasurePreserving.ae
      (show ∀ᵐ x ∂γ, x ≠ z by simp [ae_iff]))

theorem quota_least (hf : Law f) (n : ℕ) (hd : d ∈ Icc 0 (load f A)) :
    IsLeast {z ∈ Icc (0:ℝ) 1 | load f (A ∩ gaussMap^[n] ⁻¹' Iio z) = d}
      (quota f A n d) := by
  let S (z : ℝ) := gaussMap^[n] ⁻¹' Iio z
  let F (z : ℝ) := (S z).indicator f
  let g (z : ℝ) := ∫ x in A, F z x ∂phase
  have hm (z : ℝ) : MeasurableSet (S z) := measurable_gaussMap.iterate n measurableSet_Iio
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    refine continuousAt_of_dominated (F := F) (bound := fun x => ‖f x‖)
      (.of_forall (fun t => (hf.meas.indicator (hm t)).aestronglyMeasurable))
      (.of_forall (fun t => .of_forall fun x => ?_)) hf.int.norm.integrableOn ?_
    · by_cases he : x ∈ S t <;> simp [F,he]
    filter_upwards [ae_restrict_of_ae (off n z)] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [eventually_gt_nhds h] with t ht
      exact (indicator_of_mem (show x ∈ S z from h) f).trans (indicator_of_mem (show x ∈ S t from ht) f).symm
    filter_upwards [eventually_lt_nhds h] with t ht
    exact (indicator_of_notMem (show x ∉ S z from h.not_gt) f).trans
      (indicator_of_notMem (show x ∉ S t from ht.not_gt) f).symm
  have h0 : g 0 = 0 := by
    change (∫ x in A, F 0 x ∂phase) = 0
    conv_rhs => rw [← integral_zero (μ := phase.restrict A) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae Entropy.point_ae] with x hx
    exact indicator_of_notMem (show x ∉ S 0 from (hx.iter n).1.1.not_gt) f
  have h1 : g 1 = load f A := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae Entropy.point_ae] with x hx
    exact indicator_of_mem (show x ∈ S 1 from (hx.iter n).1.2) f
  obtain ⟨z,hi,hz⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show d ∈ Icc (g 0) (g 1) by rwa [h0,h1])
  have he : {u ∈ Icc (0:ℝ) 1 | load f (A ∩ S u) = d} = Icc 0 1 ∩ {u | g u = d} := by
    ext u
    simp only [mem_ofPred_eq,mem_inter_iff,load,← setIntegral_indicator (hm u)]
    rfl
  obtain ⟨q,hq⟩ := (isCompact_Icc.inter_right (isClosed_eq hc continuous_const)).exists_isLeast
    (show (Icc 0 1 ∩ {u | g u = d}).Nonempty from ⟨z,hi,hz⟩)
  unfold quota
  unfold S at he
  rw [he,hq.csInf_eq]
  exact hq

theorem quota_eq (hf : Law f) (n : ℕ) (hd : d ∈ Icc 0 (load f A)) :
    load f (A ∩ gaussMap^[n] ⁻¹' Iio (quota f A n d)) = d :=
  (quota_least hf n hd).1.2

end
end Tidal.Balance
