import Tidal.Alternation.Ratio
import Tidal.Spelling.Reading

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

def effort (k : ℕ) := ∫ x in stroke (k+1), mix trial x ∂γ

variable {s : ℝ}

theorem unit_action (hs : 0 ≤ s) (k : ℕ) :
    (∫ x in stroke (k+2), trial s x ∂γ) = ∫ x in stroke (k+1), action s x ∂γ := by
  have hm := stroke_meas (k+1)
  rw [recurrence,move (trial_test hs) _ (measurable _ hm),
    move (pushed (trial_test hs) true) _ hm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit,ae_restrict_mem hm] with x hx h
  exact image hs hx (h 0 (by omega))

private theorem trial_int (hs : 0 ≤ s) (k : ℕ) :
    IntegrableOn (trial s) (stroke (k+1)) γ := (trial_test hs).integrable.integrableOn

theorem action_int (hs : 0 ≤ s) (k : ℕ) :
    IntegrableOn (action s) (stroke (k+1)) γ := by
  apply (pushed (pushed (trial_test hs) true) false).integrable.integrableOn.congr
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit,
    ae_restrict_mem (stroke_meas (k+1))] with x hx h
  exact image hs hx (h 0 (by omega))

private theorem expand {F : ℝ → ℝ → ℝ} {k : ℕ}
    (hf : ∀ {s}, 0 ≤ s → ∀ k, IntegrableOn (F s) (stroke (k+1)) γ) :
    IntegrableOn (mix F) (stroke (k+1)) γ ∧
    (∫ x in stroke (k+1), mix F x ∂γ) = mix (fun s _ => ∫ x in stroke (k+1), F s x ∂γ) 0 := by
  have h1 := (hf (show (0:ℝ) ≤ 1/3 by norm_num) k).const_mul 248
  have h2 := (hf le_rfl k).const_mul 18
  have h3 := (hf (show (0:ℝ) ≤ 2/3 by norm_num) k).const_mul 57
  refine ⟨(h1.sub h2).sub h3,?_⟩
  unfold mix
  simpa only [Pi.sub_apply,integral_sub h1 h2,integral_const_mul] using
    integral_sub (h1.sub h2) h3

theorem compare (k : ℕ) :
    effort k ∈ Icc (80*Spelling.stationary (k+1)) (248*Spelling.stationary (k+1)) := by
  have hi := (expand (k := k) trial_int).1
  have he (c : ℝ) : c*Spelling.stationary (k+1) = ∫ _x in stroke (k+1), c ∂γ := by
    rw [setIntegral_const,smul_eq_mul,mul_comm,stroke_eq]
    rfl
  rw [he,he]
  constructor
  · refine integral_mono_ae (integrable_const _) hi ?_
    filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
    exact (sandwich (Ioo_subset_Icc_self hx)).1
  refine integral_mono_ae hi (integrable_const _) ?_
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
  exact (sandwich (Ioo_subset_Icc_self hx)).2

theorem progress (k : ℕ) :
    effort (k+1) ∈ Icc (0.39557*effort k) (0.39560*effort k) := by
  have he : effort (k+1) = ∫ x in stroke (k+1), mix action x ∂γ := by
    rw [effort,(expand trial_int).2,(expand action_int).2]
    simp only [mix,unit_action (by norm_num : (0:ℝ) ≤ 1/3),unit_action (le_refl (0:ℝ)),
      unit_action (by norm_num : (0:ℝ) ≤ 2/3)]
  have hi := (expand (k := k) trial_int).1
  have hj := (expand (k := k) action_int).1
  rw [he,effort,← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono_ae (hi.const_mul _) hj ?_
    filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit,
      ae_restrict_mem (stroke_meas (k+1))] with x hx h
    exact (ratio hx (h 0 (by omega))).1
  refine integral_mono_ae hj (hi.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit,
    ae_restrict_mem (stroke_meas (k+1))] with x hx h
  exact (ratio hx (h 0 (by omega))).2

end
end Tidal.Alternation
