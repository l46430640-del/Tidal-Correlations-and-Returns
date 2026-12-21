import Tidal.Strip.Mixed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ} {df dg : α × ℝ → X → ℂ}

omit [NormedSpace ℂ X] in
theorem Time.constant (hf : Time B f (fun _ _ => 0)) :
    ∀ᶠ z in (B.space X).l, ∀ t ∈ B.times z.1.1, f z.1 z.2 = f (z.1.1,t) z.2 := by
  obtain ⟨k,hk⟩ := Scale.uniform.mp hf
  refine Scale.uniform.mpr ⟨k,during.mpr ?_⟩
  filter_upwards [during.mp hk,B.intervals] with i hi hs t ht x hx a ha
  exact unchanged (u := fun t => f (i,t) x) hs.some.connected ha ht (fun s h => hi s h x hx)

omit [NormedSpace ℂ X] in
theorem Time.final (hf : Time B f (fun _ _ => 0)) {a : α → ℝ}
    (ha : ∀ᶠ i in B.base.l, a i ∈ B.times i)
    (h : ∀ᶠ z in (B.base.space X).l, f (z.1,a z.1) z.2 = 0) :
    ∀ᶠ z in (B.space X).l, f z.1 z.2 = 0 := by
  filter_upwards [hf.constant,Scale.lift X (B.fst.tends.eventually ha),
    (B.fst.space X).tends.eventually h] with z hz h₁ h₂
  exact (hz _ h₁).trans h₂

omit [NormedSpace ℂ X] in
theorem Time.vanish (hf : Time B f (fun _ _ => 0))
    (hs : ∀ᶠ i in B.base.l, B.times i ∈ atTop)
    (h : Tiny (B.space X) (fun z => z.1.2) (fun z => f z.1 z.2)) :
    ∀ᶠ z in (B.space X).l, f z.1 z.2 = 0 := by
  obtain ⟨c,hc,h'⟩ := h
  obtain ⟨k,hk⟩ := Scale.uniform.mp (hf.constant.and h')
  refine Scale.uniform.mpr ⟨k,during.mpr ?_⟩
  filter_upwards [during.mp hk,hs] with i hi hS t ht x hx
  have hm := (hi _ ht x hx).1
  have ht' : Tendsto (fun t => decay c t) atTop (𝓝 0) := by
    have h₁ := (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop hc)).inv_tendsto_atTop
    simpa [decay,neg_mul,Real.exp_neg,Function.comp_def,Pi.inv_def] using h₁
  apply norm_le_zero_iff.mp
  exact ge_of_tendsto ht' (Filter.Eventually.mono hS fun a ha =>
    (congrArg norm (hm a ha)).le.trans (hi a ha x hx).2)

variable {ι : Type*} [Fintype ι] {L : α × ℝ → X → ι → ℂ}
  {F : α × ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ}
  {u : α × ℝ → X → ι → ℂ}

def jet (e : X) (u : α × ℝ → X → ι → ℂ) (z : α × ℝ) (x : X) (i : ι) :=
  Jets.D e (fun y => u z y i) x

theorem Family.component (q : Family B R e L F u) (i : ι) :
    Time B (fun z x => u z x i)
      (fun z x => L z x i * u z x i + F z (x,u z x) (jet e u z x) i) := by
  filter_upwards [q.time,q.rapid.diff] with z hz hd
  have he : jet e u z.1 z.2 = fderiv ℂ (u z.1) z.2 e := by
    funext j
    let H := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j
    have h := (H.hasFDerivAt.comp z.2 hd.hasFDerivAt).fderiv
    exact congrArg (fun D : X →L[ℂ] ℂ => D e) h
  rw [he]
  exact hasDerivWithinAt_pi.mp hz i

end
end Tidal.Strip
