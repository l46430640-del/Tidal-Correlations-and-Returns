import Tidal.Taub.Coframe
import BianchiIX.Analysis.ODEVariation

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

open Metric

/-! Continuous dependence in either time direction. Only the
reference trajectory needs an a priori bound. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem between {t u : ℝ} (hu : u ∈ uIcc (0:ℝ) t) :
    |u| ≤ |t| ∧ (|t| ≤ |u| → t = u) := by
  rcases le_total 0 t with ht|ht
  · rw [uIcc_of_le ht] at hu
    rw [abs_of_nonneg hu.1,abs_of_nonneg ht]
    exact ⟨hu.2,fun h => h.antisymm hu.2⟩
  rw [uIcc_of_ge ht] at hu
  rw [abs_of_nonpos hu.2,abs_of_nonpos ht]
  exact ⟨neg_le_neg hu.1,fun h => hu.1.antisymm (neg_le_neg_iff.mp h)⟩

theorem escape {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousOn f (uIcc 0 t))
    (h0 : f 0 ≤ 1) (ht : 1 ≤ f t) :
    ∃ u ∈ uIcc (0:ℝ) t, f u = 1 ∧ ∀ v ∈ uIcc (0:ℝ) u, f v ≤ 1 := by
  let S := uIcc 0 t ∩ f ⁻¹' {1}
  have hc : IsCompact S := isCompact_uIcc.of_isClosed_subset
    (isCompact_uIcc.isClosed.isClosed_eq hf (g := fun _ => 1) continuousOn_const) inter_subset_left
  have ex (v : ℝ) (hv : v ∈ uIcc 0 t) (he : 1 ≤ f v) :
      ∃ r ∈ uIcc (0:ℝ) v, f r = 1 :=
    intermediate_value_uIcc (hf.mono (uIcc_subset_uIcc_left hv))
      (show (1:ℝ) ∈ uIcc (f 0) (f v) from ⟨min_le_of_left_le h0,le_max_of_le_right he⟩)
  obtain ⟨u,hu,hh⟩ := hc.exists_isMinOn (show S.Nonempty from by
    obtain ⟨u,hu,he⟩ := ex t right_mem_uIcc ht
    exact ⟨u,hu,he⟩) continuous_abs.continuousOn
  refine ⟨u,hu.1,hu.2,?_⟩
  intro v hv
  by_contra! hl
  obtain ⟨w,hw,he⟩ := ex v (uIcc_subset_uIcc_left hu.1 hv) hl.le
  have hw' := uIcc_subset_uIcc_left hv hw
  have ha : |u| ≤ |w| := hh (show w ∈ S from ⟨uIcc_subset_uIcc_left hu.1 hw',he⟩)
  have h : f u = 1 := hu.2
  rw [(between hv).2 (ha.trans (between hw).1)] at h
  exact hl.ne h.symm

theorem compare {F : E → E} {x y : ℝ → E} {M t : ℝ} {K : ℝ≥0}
    (hl : LipschitzOnWith K F (closedBall 0 (M+1)))
    (hx : ∀ v ∈ uIcc 0 t, HasDerivAt x (F (x v)) v)
    (hy : ∀ v ∈ uIcc 0 t, HasDerivAt y (F (y v)) v)
    (hb : ∀ v ∈ uIcc 0 t, ‖y v‖ ≤ M)
    (hd : ‖x 0-y 0‖*exp (K* |t|) < 1) :
    ‖x t-y t‖ ≤ ‖x 0-y 0‖*exp (K* |t|) := by
  have hr (u : ℝ) (hu : u ∈ uIcc 0 t)
      (he : ∀ v ∈ uIcc 0 u, ‖x v-y v‖ ≤ 1) :
      ‖x u-y u‖ ≤ ‖x 0-y 0‖*exp (K* |t|) := by
    have hs := uIcc_subset_uIcc_left hu
    have hg := BianchiIX.ode_norm_le_gronwall_uIcc
      (f := fun v => x v-y v) (df := fun v => F (x v)-F (y v)) (t₀ := 0) (t := u)
      (K := K) (ε := 0) (fun v hv => (hx v (hs hv)).sub (hy v (hs hv))) le_rfl (by
        intro v hv
        rw [add_zero]
        apply hl.norm_sub_le
        · rw [mem_closedBall,dist_zero_right]
          linarith only [norm_sub_norm_le (x v) (y v),he v hv,hb v (hs hv)]
        rw [mem_closedBall,dist_zero_right]
        linarith only [hb v (hs hv)])
    rw [gronwallBound_ε0,sub_zero] at hg
    refine hg.trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (between hu).1 K.coe_nonneg)) (norm_nonneg _)
  apply hr _ right_mem_uIcc
  intro v hv
  by_contra! he
  have hh : ‖x 0-y 0‖ ≤ 1 :=
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (by positivity : 0 ≤ (K:ℝ)* |t|))).trans hd.le
  have hc := ((HasDerivAt.continuousOn hx).sub (HasDerivAt.continuousOn hy)).norm
  obtain ⟨u,hu,he',ha⟩ := escape (hc.mono (uIcc_subset_uIcc_left hv)) hh he.le
  exact he'.not_lt ((hr u (uIcc_subset_uIcc_left hv hu) ha).trans_lt hd)

end
end Tidal.Zoom
