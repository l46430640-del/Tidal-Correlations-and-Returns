import Tidal.Volterra.Differential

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


theorem differential (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ paths K U) :
    HasFDerivAt (lift f) (operator (lift (fderiv ℝ f) x)) x := by
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hu).mp hf |>.2
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε he
  have ha : ∀ᶠ y in 𝓝 x, ∀ t, ‖f (y t)-f (x t)-fderiv ℝ f (x t) (y t-x t)‖ ≤
      ε*‖y t-x t‖ := by
    refine tube fun t => ?_
    have hc : Continuous (fun z : C(K,E) × K => (z.1 z.2,x z.2)) :=
      continuous_eval.prodMk (x.continuous.comp continuous_snd)
    exact (hc.tendsto (x,t)).eventually
      (remainder ((hf.contDiffAt (hu.mem_nhds (hx t))).of_le (by simp)) he)
  filter_upwards [ha,(open_paths hu).mem_nhds hx] with y hy hz
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  simp only [ContinuousMap.sub_apply,operator_apply,lift_apply hd.continuousOn hx,
    lift_apply hf.continuousOn hx,lift_apply hf.continuousOn hz]
  exact (hy t).trans (mul_le_mul_of_nonneg_left ((y-x).norm_coe_le_norm t) he.le)

theorem lift_nat (hu : IsOpen U) (n : ℕ) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ n (lift (K := K) f) (paths K U) := by
  induction n generalizing F with
  | zero => exact mod_cast contDiffOn_zero.mpr (lift_cont hu hf.continuousOn)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (open_paths hu)]
    refine ⟨fun x hx => (differential hu hf hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hu).mp hf).2
    apply (operators.contDiff.comp_contDiffOn (ih hd)).congr
    exact fun x hx => (differential hu hf hx).fderiv

theorem superpose (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (lift (K := K) f) (paths K U) :=
  contDiffOn_infty.mpr fun n => lift_nat hu n hf

end
end Tidal.Volterra
