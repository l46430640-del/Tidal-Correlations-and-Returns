import Tidal.Regularity.Order
import Tidal.Stability.Observable

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Regularity
noncomputable section
open scoped NNReal

open Stability Real
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {E : System ι} {f g u : Point → Vec ι} {n k : ℕ}
  {A B t P e b C x : ℝ}
variable {p v : Point} {K : Set Point}
abbrev Values (ι : Type) := Point × Vec ι
variable {H : Values ι → ℝ}

def view (f : Point → Vec ι) (p : Point) : Values ι := (p,f p)

def old (p : Values (Levels ι)) : Values ι := (p.1, layer 0 p.2)

def velocity (E : System ι) (v : Point) (p : Values (Levels ι)) : Values ι :=
  let q := (p.1.1,layer 0 p.2)
  let X := layer 1 p.2
  (v, v.1 • E.F q + (v.2 • X - v.1 • (E.V q*X)))

def response (E : System ι) (v : Point) (H : Values ι → ℝ) (p : Values (Levels ι)) :=
  fderiv ℝ H (old p) (velocity E v p)

theorem smooth_velocity (E : System ι) (v : Point) : ContDiff ℝ ∞ (velocity E v) := by
  have hq : ContDiff ℝ ∞ (fun p : Values (Levels ι) => (p.1.1,layer 0 p.2)) :=
    contDiff_fst.fst.prodMk ((smooth_layer _).comp contDiff_snd)
  have hx : ContDiff ℝ ∞ (fun p : Values (Levels ι) => layer 1 p.2) :=
    (smooth_layer _).comp contDiff_snd
  exact contDiff_const.prodMk (((E.force.comp hq).const_smul _).add
    ((hx.const_smul _).sub (((E.velocity.comp hq).mul hx).const_smul _)))

theorem smooth_response (E : System ι) (v : Point) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (response E v H) :=
  ((hH.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst.prodMk ((smooth_layer 0).comp contDiff_snd))).clm_apply (smooth_velocity E v)

theorem vel (hf : Sol E P f) (v p : Point) :
    fderiv ℝ (view f) p v = velocity E v (view (lift f) p) := by
  have he : fderiv ℝ (view f) p v = (v,D v f p) := by
    rw [derivative hf.smooth]
    change fderiv ℝ (fun q => (id q,f q)) p v = _
    rw [((hasFDerivAt_id (𝕜 := ℝ) p).prodMk
      (hf.smooth.differentiable (by simp) p).hasFDerivAt).fderiv]
    rfl
  rw [he,direction hf]
  rfl

theorem respond (hf : Sol E P f) (hH : ContDiff ℝ ∞ H) (v : Point) :
    Weaver.diff v (H ∘ view f) = response E v H ∘ view (lift f) := by
  have hv : ContDiff ℝ ∞ (view f) := contDiff_id.prodMk hf.smooth
  funext p
  rw [Weaver.diff,fderiv_comp _ (hH.differentiable (by simp) _)
    (hv.differentiable (by simp) _),ContinuousLinearMap.comp_apply,vel hf]
  rfl

/-- The observable can depend on the point as well as the state.
This permits an arbitrary fixed smooth initial connection. -/
theorem local_lipschitz (hf : Sol E P f) (hH : ContDiff ℝ ∞ H) (hK : IsCompact K) :
    ∃ C > (0:ℝ), ∀ g : Point → Vec ι, ∀ p ∈ K, ‖g p-f p‖ ≤ 1 →
      |H (view g p)-H (view f p)| ≤ C*‖g p-f p‖ := by
  let _ := FiniteDimensional.proper ℝ (Values ι)
  have hv : Continuous (view f) := continuous_id.prodMk hf.smooth.continuous
  have hs := (hK.image hv).cthickening (r := 1)
  obtain ⟨L,hL⟩ := (hH.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  refine ⟨L+1,by positivity,fun g p hp he => ?_⟩
  have hx : ‖view g p-view f p‖ = ‖g p-f p‖ := by simp [view,Prod.norm_def]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))
  rw [← hx]
  have hu := mem_image_of_mem (view f) hp
  apply hL.norm_sub_le _ (Metric.self_subset_cthickening _ hu)
  apply Metric.closedBall_subset_cthickening hu 1
  rw [Metric.mem_closedBall,dist_eq_norm,hx]
  exact he

end
end Tidal.Regularity
