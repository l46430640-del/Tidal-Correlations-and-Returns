import Tidal.Strip.Conserved

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}

omit [NormedSpace ℂ X] in
theorem slices {Q : (α × ℝ) × X → Prop} :
    (∀ᶠ z in (B.space X).l, Q z) ↔
      ∀ᶠ z in (B.base.space X).l, ∀ t ∈ B.times z.1, Q ((z.1,t),z.2) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Scale.uniform.mp h
    exact Scale.uniform.mpr ⟨k,(during.mp hk).mono fun _ hi x hx t ht => hi t ht x hx⟩
  · intro h
    obtain ⟨k,hk⟩ := Scale.uniform.mp h
    exact Scale.uniform.mpr ⟨k,during.mpr (hk.mono fun _ hi t ht x hx => hi x hx t ht)⟩

theorem Regular.congr (hf : Regular B R f)
    (h : ∀ᶠ z in (B.space X).l, f z.1 z.2 = g z.1 z.2) : Regular B R g := by
  apply slices.mpr
  filter_upwards [slices.mp hf,Scale.uniform_near (slices.mp h)] with z hz hn t ht
  have he : f (z.1,t) =ᶠ[𝓝 z.2] g (z.1,t) := hn.mono fun _ hi => hi t ht
  have hm : ∀ᶠ w in 𝓝[B.times z.1 ×ˢ (univ : Set X)] (t,z.2),
      f (z.1,w.1) w.2 = g (z.1,w.1) w.2 := by
    filter_upwards [eventually_mem_nhdsWithin,continuousAt_snd.continuousWithinAt.eventually hn]
      with w hw hi
    exact hi _ hw.1
  have hi := hz t ht
  refine ⟨hi.joint.congr_of_eventuallyEq_of_mem (hm.mono fun _ h' => h'.symm) ⟨ht,mem_univ _⟩,
    hi.diff.congr_of_eventuallyEq he.symm,?_⟩
  intro hr
  rw [← he.self_of_nhds]
  exact hi.real hr

omit [NormedSpace ℂ X] in
theorem Time.congr {df dg : α × ℝ → X → ℂ} (hf : Time B f df)
    (h : ∀ᶠ z in (B.space X).l, f z.1 z.2 = g z.1 z.2)
    (hd : ∀ᶠ z in (B.space X).l, df z.1 z.2 = dg z.1 z.2) : Time B g dg := by
  apply slices.mpr
  filter_upwards [slices.mp hf,slices.mp h,slices.mp hd] with z hz he hm t ht
  change HasDerivWithinAt (fun r => g (z.1,r) z.2) (dg (z.1,t) z.2) (B.times z.1) t
  rw [← hm t ht]
  exact (hz t ht).congr_of_mem (fun r hr => (he r hr).symm) ht

theorem fast_of_congr (hf : Fast B R f)
    (h : ∀ᶠ z in (B.space X).l, f z.1 z.2 = g z.1 z.2) : Fast B R g :=
  ⟨hf.1.congr h,hf.2.congr h⟩

end
end Tidal.Strip
