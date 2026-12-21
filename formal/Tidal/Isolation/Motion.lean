import Tidal.Isolation.Inverse
import Tidal.Volterra.Curve

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {x : ℝ → E} {f : E → E} {s t : ℝ}

def chord (s t r : ℝ) := t+(s-t)*r

theorem stays (ht : 0 ≤ t) (hs : 0 ≤ s) {r : ℝ} (hr : r ∈ unitInterval) :
    0 ≤ chord s t r := by
  unfold chord
  nlinarith [mul_nonneg hs hr.1,mul_nonneg ht (sub_nonneg.mpr hr.2)]

def curve (x : ℝ → E) (t s : ℝ) : Trajectory E :=
  Volterra.lift (fun r : ℝ => x r)
    ⟨fun r => chord s t r, by unfold chord; fun_prop⟩

omit [NormedSpace ℝ E] in
theorem point (hx : ContinuousOn x (Ici 0)) (ht : 0 ≤ t) (hs : 0 ≤ s) (r : unitInterval) :
    curve x t s r = x (chord s t r) :=
  lift_apply (U := Ici 0) hx (fun u => stays ht hs u.2) r

omit [NormedSpace ℝ E] in
theorem shrink (hx : ContinuousOn x (Ici 0)) (ht : 0 ≤ t) :
    Tendsto (curve x t) (𝓝[Ici 0] t) (𝓝 (ContinuousMap.const unitInterval (x t))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,h⟩ := Metric.continuousWithinAt_iff.mp (hx t ht) ε he
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hd),self_mem_nhdsWithin]
    with s hs hp
  rw [dist_eq_norm,ContinuousMap.norm_lt_iff _ he]
  intro r
  rw [ContinuousMap.sub_apply,point hx ht hp,ContinuousMap.const_apply,← dist_eq_norm]
  apply h (stays ht hp r.2)
  rw [Real.dist_eq,chord,add_sub_cancel_left,abs_mul,abs_of_nonneg r.2.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) r.2.2).trans_lt (by
    rwa [mem_ball,Real.dist_eq] at hs)

variable [CompleteSpace E]

theorem rescale (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (g : Trajectory E) (hg : ∀ r, g r = f (curve x t s r)) :
    curve x t s - (s-t) • integral g = ContinuousMap.const unitInterval (x t) := by
  have hc : ContinuousOn x (Ici 0) := fun _ hu => (hx _ hu).continuousAt.continuousWithinAt
  have hd (r) (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (extend (curve x t s)) (extend ((s-t) • g) r) r := by
    have hu : r ∈ unitInterval := Ioo_subset_Icc_self hr
    have hj : HasDerivAt (chord s t) (s-t) r := by
      convert! (((hasDerivAt_id' r).const_mul (s-t)).const_add t) using 1
      ring
    have he := (hx _ (stays ht hs hu)).scomp r hj
    rw [show extend ((s-t) • g) r = ((s-t) • g) (⟨r,hu⟩ : unitInterval) from
      extend_eq _ ⟨r,hu⟩,ContinuousMap.smul_apply,hg,point hc ht hs]
    apply he.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with v hv
    let w : unitInterval := ⟨v,Ioo_subset_Icc_self hv⟩
    exact (Volterra.extend_eq _ w).trans (point hc ht hs w)
  have h0 : curve x t s 0 = x t := by simp [point hc ht hs,chord]
  have hj := (relation h0).mpr hd
  rw [map_smul] at hj
  exact sub_eq_iff_eq_add.mpr hj

/-- Local analyticity, up to and including the initial section. -/
theorem autonomous (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    (hf : ∀ y, ContDiffAt ℝ ω f y) : ContDiffOn ℝ ω x (Ici 0) := by
  intro t ht
  have hc : ContinuousOn x (Ici 0) := fun _ hu => (hx _ hu).continuousAt.continuousWithinAt
  obtain ⟨g,hg,he⟩ := analytic (hf (x t))
  obtain ⟨u,hu,hv⟩ := implicit (integral.contDiff.contDiffAt.comp _ hg)
  let ev : Trajectory E →L[ℝ] E := ContinuousMap.evalCLM ℝ 1
  have h₀ : ContDiffAt ℝ ω (ev ∘ u) (t-t) := by
    rw [sub_self]; exact ev.contDiff.contDiffAt.comp _ hu
  have ha := h₀.comp (f := fun s => s-t) t (by fun_prop)
  have hl : Tendsto (fun s => (s-t,curve x t s)) (𝓝[Ici 0] t) (𝓝 (0,ContinuousMap.const
      unitInterval (x t))) := by
    have hm : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 t)).sub_const t
    exact (hm.mono_left nhdsWithin_le_nhds).prodMk_nhds (shrink hc ht)
  apply ha.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [hl.eventually hv,(shrink hc ht).eventually he,self_mem_nhdsWithin] with s hs hh hp
  change x s = u (s-t) 1
  rw [show u (s-t) = curve x t s from hs (rescale hx ht hp _ hh),point hc ht hp]
  simp [chord]

end
end Tidal.Isolation
