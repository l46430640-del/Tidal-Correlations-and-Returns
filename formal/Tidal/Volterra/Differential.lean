import Tidal.Volterra.Tube

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open scoped ContDiff Classical
variable {K E F G : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : Set E} {f : E → F} {x : C(K,E)}


/-- A path of linear operators acting pointwise on paths. -/
def operator (A : C(K,E →L[ℝ] F)) : C(K,E) →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun t => A t (h t),A.continuous.clm_apply h.continuous⟩
      map_add' := fun x y => by ext t; exact map_add (A t) (x t) (y t)
      map_smul' := fun c x => by ext t; exact map_smul (A t) c (x t) }
    ‖A‖ (by
      intro h
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      exact ((A t).le_opNorm (h t)).trans (mul_le_mul (A.norm_coe_le_norm t)
        (h.norm_coe_le_norm t) (norm_nonneg (h t)) (norm_nonneg A)))

def operators : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    { toFun := fun a : C(K,E →L[ℝ] F) => operator a
      map_add' := fun a b => by ext h t; rfl
      map_smul' := fun c a => by ext h t; rfl }
    1 (by
      intro a
      rw [one_mul]
      exact (operator a).opNorm_le_bound (norm_nonneg a) (fun h => by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
        exact ((a t).le_opNorm (h t)).trans (mul_le_mul (a.norm_coe_le_norm t)
          (h.norm_coe_le_norm t) (norm_nonneg (h t)) (norm_nonneg a))))

theorem operator_apply (A : C(K,E →L[ℝ] F)) (h : C(K,E)) (t : K) :
    operator A h t = A t (h t) := rfl

theorem remainder {a : E} (hf : ContDiffAt ℝ 1 f a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : E × E in 𝓝 (a,a),
      ‖f z.1-f z.2-fderiv ℝ f z.2 (z.1-z.2)‖ ≤ ε*‖z.1-z.2‖ := by
  have hd := hf.hasStrictFDerivAt one_ne_zero
  have hc : ContinuousAt (fderiv ℝ f) a := hf.continuousAt_fderiv one_ne_zero
  have hh : ∀ᶠ z : E × E in 𝓝 (a,a),
      ‖fderiv ℝ f a-fderiv ℝ f z.2‖ < ε/2 := by
    filter_upwards [(hc.tendsto.comp (continuous_snd.tendsto (a,a))).eventually
      (ball_mem_nhds _ (half_pos he))] with z hz
    rw [← dist_eq_norm_sub,dist_comm]; exact hz
  filter_upwards [(hasStrictFDerivAt_iff_isLittleO.mp hd).bound (half_pos he),hh]
    with z hz hg
  let w := z.1-z.2
  have h := ((fderiv ℝ f a-fderiv ℝ f z.2).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hg.le (norm_nonneg _))
  have hl := (norm_add_le _ _).trans (add_le_add hz h)
  rw [sub_apply,sub_add_sub_cancel,← add_mul,add_halves] at hl
  exact hl

end
end Tidal.Volterra
