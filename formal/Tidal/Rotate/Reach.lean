import Tidal.Rotate.Center
import Tidal.Rotate.Bound
import Tidal.Rotate.Turn

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

/-! The same comparison detects whether the time box fits. A very
early fixed slice has too much expansion to lie inside that box. -/

open Metric

theorem reach {M : ℝ} (hM : 0 ≤ M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (d : Chart) (g : Rotation) (τ : ℝ),
      d.o.a ≤ d.t → d.o.a < τ → 2*d.H < d.o.h τ →
      ‖d.chart 0 0-g.model 0 0‖*D < 1 → band M ⊆ d.domain := by
  have hc := isCompact_closedBall (0:Space) (Rotation.envelope M+1)
  obtain ⟨K,hK⟩ := (law.temporal.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  refine ⟨exp (K*M),one_le_exp (by positivity),?_⟩
  intro d g τ ht hτ hh he u hu
  have hH := (d.positive ht).1
  have hlt : τ ≤ d.t := by
    by_contra! h
    have hm : d.o.h τ ≤ d.H := d.o.h_le ht h.le
    linarith only [hh,hm,hH]
  let r := (τ-d.t)*d.H
  have hr : r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt) hH.le
  have ha : d.clock r = τ := by rw [Chart.clock,show r = _ from rfl,mul_div_cancel_right₀ _ hH.ne']; ring
  have valid (v : ℝ) (hv : r ≤ v) : v ∈ d.domain := by
    exact hτ.trans_le (ha ▸ add_le_add_right (div_le_div_of_nonneg_right hv hH.le) d.t :
      τ ≤ d.clock v)
  by_cases hl : r ≤ u
  · exact valid _ hl
  have hb : r ∈ band M := abs_le.mpr
    ⟨(abs_le.mp (show |u| ≤ M from hu)).1.trans (not_le.mp hl).le,hr.trans hM⟩
  have hb' : (0:ℝ) ∈ band M := by simpa [band] using hM
  have h₁ := (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show |r| ≤ M from hb) K.coe_nonneg))
    (norm_nonneg (d.chart 0 0-g.model 0 0))).trans_lt he
  have h₂ := compare (x := fun t => d.chart t 0) (y := fun t => g.model t 0) hK
    (fun v hv => (d.solution ht).time v (valid _ (by rw [uIcc_of_ge hr] at hv; exact hv.1)) 0)
    (fun _ _ => g.homogeneous.time _ trivial 0)
    (fun _ hv => g.bounded hM _ (inner hb hv) _ hb') h₁
  have hv := (norm_le_pi_norm (d.chart r 0-g.model r 0).1 1).trans_lt
    ((norm_fst_le _).trans_lt (h₂.trans_lt h₁))
  change ‖d.o.h (d.clock r)/d.H-1‖ < 1 at hv
  rw [ha,Real.norm_eq_abs] at hv
  have hl' := (div_lt_iff₀ hH).mp (by linarith only [(abs_lt.mp hv).2] : d.o.h τ/d.H < 2)
  exact (hh.asymm hl').elim

end
end Tidal.Zoom
