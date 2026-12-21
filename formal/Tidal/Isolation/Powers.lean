import Tidal.Volterra.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {n : ℕ} (p : E [×n]→L[ℝ] F)

omit [NormedSpace ℝ E] in
theorem replace [DecidableEq (Fin n)] (x : Fin n → Trajectory E) (i : Fin n) (y : Trajectory E) (t : unitInterval) :
    (fun j => Function.update x i y j t) = Function.update (fun j => x j t) i (y t) := by
  ext j
  by_cases h : j = i <;> simp [h]

def action : MultilinearMap ℝ (fun _ : Fin n => Trajectory E) (Trajectory F) where
  toFun := fun x => ⟨fun t => p (fun i => x i t),
    p.cont.comp (continuous_pi fun i => (x i).continuous)⟩
  map_update_add' := by
    intro _ x i y z
    ext t
    change p (fun j => Function.update x i (y+z) j t) =
      p (fun j => Function.update x i y j t)+p (fun j => Function.update x i z j t)
    rw [replace,replace,replace,ContinuousMap.add_apply,p.map_update_add]
  map_update_smul' := by
    intro _ x i c y
    ext t
    change p (fun j => Function.update x i (c • y) j t) =
      c • p (fun j => Function.update x i y j t)
    rw [replace,replace,ContinuousMap.smul_apply,p.map_update_smul]

theorem size (x : Fin n → Trajectory E) : ‖action p x‖ ≤ ‖p‖*∏ i, ‖x i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (p.le_opNorm (fun i => x i t)).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (x i).norm_coe_le_norm t))
    (norm_nonneg _))

def powers (q : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ (Trajectory E) (Trajectory F) :=
  fun n => (action (q n)).mkContinuous ‖q n‖ (size (q n))

theorem bound (q : FormalMultilinearSeries ℝ E F) (n : ℕ) :
    ‖powers q n‖ ≤ ‖q n‖ :=
  (action (q n)).mkContinuous_norm_le (norm_nonneg _) (size (q n))

variable {x : E} {f : E → F}

theorem analytic [CompleteSpace F] (h : ContDiffAt ℝ ω f x) :
    ∃ g : Trajectory E → Trajectory F,
      ContDiffAt ℝ ω g (ContinuousMap.const unitInterval x) ∧
      ∀ᶠ y in 𝓝 (ContinuousMap.const unitInterval x), ∀ t, g y t = f (y t) := by
  obtain ⟨q,r,hq⟩ := h.analyticAt
  obtain ⟨d,hd,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.r_pos
  obtain ⟨C,_,hc⟩ := q.norm_mul_pow_le_of_lt_radius (hr.trans_le hq.r_le)
  have hp : (d : ENNReal) ≤ (powers q).radius :=
    (powers q).le_radius_of_bound C fun n =>
      (mul_le_mul_of_nonneg_right (bound q n) (by positivity)).trans (hc n)
  let z := ContinuousMap.const unitInterval x
  have hs := (powers q).hasFPowerSeriesOnBall (hd.trans_le hp)
  refine ⟨fun y => (powers q).sum (y-z),?_,?_⟩
  · have he := hs.analyticAt.contDiffAt (n := ω)
    rw [← sub_self z] at he
    exact he.comp (f := fun y => y-z) z (contDiffAt_id.sub contDiffAt_const)
  have ht : Tendsto (fun y => y-z) (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 z)).sub_const z
  filter_upwards [ht.eventually (eball_mem_nhds (0 : Trajectory E) hd)] with y hy t
  have hn : ‖y-z‖ₑ < d := mem_eball_zero_iff.mp hy
  have hj : ‖(y-z) t‖ₑ < r := lt_of_le_of_lt
    (enorm_le_iff_norm_le.mpr ((y-z).norm_coe_le_norm t)) (hn.trans hr)
  have he := (ContinuousMap.evalCLM ℝ t).hasSum (hs.hasSum (mem_eball_zero_iff.mpr
    (hn.trans_le hp)))
  rw [zero_add] at he
  have hv := hq.hasSum (mem_eball_zero_iff.mpr hj)
  rw [show x+(y-z) t = y t from add_sub_cancel ..] at hv
  exact he.unique hv

end
end Tidal.Isolation
