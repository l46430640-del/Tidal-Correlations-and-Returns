import Tidal.Strip.Mild
import Tidal.Strip.Family

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}

theorem real_direction {x : X} {u : X → ℂ} (hr : x ∈ R) (he : e ∈ R)
    (hf : DifferentiableAt ℂ u x) (hu : ∀ᶠ y in 𝓝 x, y ∈ R → (u y).im = 0) :
    (Jets.D e u x).im = 0 := by
  let l (r : ℝ) := x + r • e
  have hl : HasDerivAt l e 0 := by
    simpa only [one_smul,l] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have h0 : l 0 = x := by simp [l]
  have hd : HasFDerivAt u (fderiv ℂ u x) (l 0) := h0.symm ▸ hf.hasFDerivAt
  have hm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hd.restrictScalars ℝ).comp_hasDerivAt 0 hl)
  have ht : Tendsto l (𝓝 0) (𝓝 x) := h0 ▸ hl.continuousAt
  apply hm.unique (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const 0 (0:ℝ)) ?_)
  filter_upwards [ht.eventually hu] with r h
  exact h (R.add_mem hr (R.smul_mem _ he))

theorem Regular.spatial [FiniteDimensional ℂ X] (hf : Regular B R f) (he : e ∈ R) :
    Regular B R (fun z => Jets.D e (f z)) := by
  obtain ⟨k,hk⟩ := Scale.uniform.mp hf
  refine Scale.uniform.mpr ⟨k,during.mpr ?_⟩
  filter_upwards [during.mp hk,B.intervals] with i hi hs
  let U := ball (0:X) (B.base.size k i)
  let O : Set (ℝ × X) := univ ×ˢ U
  have hu {t : ℝ} (ht : t ∈ B.times i) {x : X} (hx : x ∈ U) :=
    hi t ht x (mem_ball_zero_iff.mp hx)
  have h₁ := Disk.continuous_fderiv (u := fun t => f (i,t)) (O := O)
    hs.some.closed (isOpen_univ.prod isOpen_ball)
    (fun z hz => (hu hz.1.1 hz.2.2).joint.mono inter_subset_left)
    (fun _ ht _ hx => (hu ht hx.2).diff)
  intro t ht x hx
  have hx' : x ∈ U := mem_ball_zero_iff.mpr hx
  refine ⟨?_,Disk.variation _ isOpen_ball (fun y hy => (hu ht hy).diff) hx',?_⟩
  · have hj := h₁ (t,x) ⟨⟨ht,mem_univ _⟩,mem_univ _,hx'⟩
    have ho : O ∈ 𝓝 (t,x) := (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hx'⟩
    rw [continuousWithinAt_inter ho] at hj
    exact hj.clm_apply continuousWithinAt_const
  · intro hr
    exact real_direction hr he (hu ht hx').diff
      ((isOpen_ball.eventually_mem hx').mono fun _ hy => (hu ht hy).real)

theorem Fast.spatial [FiniteDimensional ℂ X] (hf : Fast B R f) (he : e ∈ R) :
    Fast B R (fun z => Jets.D e (f z)) :=
  ⟨hf.1.spatial he,(hf.rapid.derivative B.late e).size⟩

theorem Fast.iterate [FiniteDimensional ℂ X] (hf : Fast B R f) (he : e ∈ R) (k : ℕ) :
    Fast B R (fun z => (Jets.D e)^[k] (f z)) := by
  induction k with
  | zero => exact hf
  | succ k ih => simp only [Function.iterate_succ_apply']; exact ih.spatial he

end
end Tidal.Strip
