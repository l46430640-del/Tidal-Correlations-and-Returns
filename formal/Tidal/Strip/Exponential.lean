import Tidal.Strip.Band
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Disk Bounds
variable {α : Type*} {c C t : ℝ} {S : Set ℝ}

def decay (c t : ℝ) := Real.exp (-c*t)

theorem decay_pos (c t : ℝ) : 0 < decay c t := Real.exp_pos _

theorem integral_limit (hc : 0 < c) :
    Tendsto (fun x => decay c x / c) atTop (𝓝 0) := by
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop hc)).inv_tendsto_atTop
  simpa [decay,neg_mul,Real.exp_neg,Function.comp_def] using ht.div_const c

theorem tail (hc : 0 < c) (hs : S ⊆ Ioi t) :
    IntegrableOn (decay c) S ∧ (∫ x in S, decay c x) ≤ decay c t / c := by
  have hi : IntegrableOn (decay c) (Ioi t) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) t
  refine ⟨hi.mono_set hs, (setIntegral_mono_set hi (.of_forall fun _ =>
    (decay_pos _ _).le) (.of_forall fun _ hx => hs hx)).trans ?_⟩
  unfold decay
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc)]
  simp

theorem envelope (B : Band α) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ i in B.base.l, Envelope (B.times i) (fun t => C * decay c t) := by
  have ht := (integral_limit hc).const_mul (512*C)
  obtain ⟨t,ht⟩ := (ht.eventually (ge_mem_nhds (by simp : 512*C*0 < 1))).exists
  have hm : ∀ᶠ z in B.scale.l, t < z.2 := B.late.top.eventually (eventually_gt_atTop _)
  filter_upwards [during.mp hm] with i hi
  have h := tail (t := t) hc (show B.times i ⊆ Ioi t from fun _ hx => hi _ hx)
  refine ⟨fun _ _ => mul_nonneg hC (decay_pos _ _).le,h.1.const_mul C,?_⟩
  rw [integral_const_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans ht

theorem estimate (S : Set ℝ) (t : ℝ) (hc : 0 < c) (hC : 0 ≤ C) :
    remaining S (fun x => C * decay c x) t ≤ decay c t * (C/c) := by
  unfold remaining
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (tail hc (show S ∩ Ioi t ⊆ Ioi t from inter_subset_right)).2 hC).trans_eq ?_
  ring

theorem tiny_decay {s : Scale α} (A : α → ℝ) (hc : 0 < c) :
    Tiny s A (fun i => decay c (A i)) :=
  ⟨c,hc,.of_forall fun i => Real.norm_of_nonneg (decay_pos c (A i)).le |>.le⟩

end
end Tidal.Strip
