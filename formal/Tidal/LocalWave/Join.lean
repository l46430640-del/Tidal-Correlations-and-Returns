import Tidal.LocalWave.FinalPotential
import Tidal.Strip.Patch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {u : α × ℝ → X → State}
variable {s : Scale α} {a b : α → ℝ}
  {r t w : α → X → State}
variable {v : α × ℝ → X → State} {P Q : α × ℝ → X → ℂ}

/-- An exact solution on a band, with one primitive of the polarization
and uniform bounds for the potential and inverse density. -/
structure Model (B : Band α) (R : Submodule ℝ X) (e : X)
    (u : α × ℝ → X → State) (Q : α × ℝ → X → ℂ) : Prop where
  exact : Exact B R e u
  potential : Potential B R e u Q
  bounded : Control B R Q
  inverse : Bounds.Bounded (B.space X) (fun z => invn (u z.1 z.2))

theorem jet_eq (e : X) (hv : ∀ᶠ z in (B.space X).l, u z.1 z.2 = v z.1 z.2) :
    ∀ᶠ z in (B.space X).l, jet e u z.1 z.2 = jet e v z.1 z.2 := dx_eq e hv

theorem Exact.congr (h : Exact B R e u)
    (hv : ∀ᶠ z in (B.space X).l, u z.1 z.2 = v z.1 z.2) : Exact B R e v := by
  have hd := jet_eq e hv
  refine ⟨⟨fun j => (h.1.reg j).congr (hv.mono fun _ he => congrFun he j),?_,?_⟩,?_⟩
  · intro j
    apply (h.1.time j).congr (hv.mono fun _ he => congrFun he j)
    filter_upwards [hv,hd] with z hz he
    unfold velocity
    rw [hz,he]
  · filter_upwards [h.1.slope,hv,hd] with z hs hz he
    rwa [← he,← hz]
  · filter_upwards [h.2,hv,hd] with z hs hz he
    unfold constraint at *
    rwa [← he,← hz]

theorem Potential.congr (h : Potential B R e u P)
    (hv : ∀ᶠ z in (B.space X).l, u z.1 z.2 = v z.1 z.2)
    (hq : ∀ᶠ z in (B.space X).l, P z.1 z.2 = Q z.1 z.2) : Potential B R e v Q := by
  have hr := h.reg.congr hq
  refine ⟨hr,?_,?_⟩
  · apply h.time.congr hq
    filter_upwards [hv] with z hz
    unfold flux
    rw [hz]
  · apply (hr.space e).eq
    filter_upwards [h.space.value h.reg,hv,Scale.uniform_near hq] with z hd hz he
    have hn : P z.1 =ᶠ[𝓝 z.2] Q z.1 := he
    rw [← (Jets.D_congr e hn).self_of_nhds,hd,hz]

theorem Model.congr (h : Model B R e u P)
    (hv : ∀ᶠ z in (B.space X).l, u z.1 z.2 = v z.1 z.2)
    (hq : ∀ᶠ z in (B.space X).l, P z.1 z.2 = Q z.1 z.2) : Model B R e v Q :=
  ⟨h.exact.congr hv,h.potential.congr hv hq,⟨h.bounded.reg.congr hq,h.bounded.size.congr hq⟩,
    h.inverse.congr (hv.mono fun _ he => congrArg invn he)⟩

theorem Model.union (q : Cut s a b) (hl : Model q.left R e u Q) (hr : Model q.right R e u Q) :
    Model q.full R e u Q := by
  have hf := hl.exact.1
  have hg := hr.exact.1
  have hc := q.regular hl.bounded.reg hr.bounded.reg
  have hp : Potential q.full R e u Q :=
    ⟨hc,q.time hl.potential.time hr.potential.time,
      (hc.space e).eq (q.both (hl.potential.space.value hl.bounded.reg)
        (hr.potential.space.value hr.bounded.reg))⟩
  exact ⟨⟨⟨fun j => q.regular (hf.reg j) (hg.reg j),fun j => q.time (hf.time j) (hg.time j),
    q.both hf.slope hg.slope⟩,q.both hl.exact.2 hr.exact.2⟩,
    hp,⟨hc,q.size hl.bounded.size hr.bounded.size⟩,q.size hl.inverse hr.inverse⟩

theorem Model.join (q : Cut s a b) (hl : Model q.left R e u P) (hr : Model q.right R e v Q)
    (hs : ∀ᶠ z in (s.space X).l, fields u b z.1 z.2 = fields v b z.1 z.2)
    (hp : ∀ᶠ z in (s.space X).l, P (z.1,b z.1) z.2 = Q (z.1,b z.1) z.2) :
    Model q.full R e (patch b u v) (patch b P Q) :=
  union q (hl.congr (q.patch_left hs) (q.patch_left hp))
    (hr.congr (q.patch_right u v) (q.patch_right P Q))

end
end Tidal.LocalWave
