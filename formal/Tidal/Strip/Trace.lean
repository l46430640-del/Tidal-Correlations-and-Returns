import Tidal.Strip.Accurate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {a b : α → ℝ} {γ : ℝ} {u : α → X → ℂ}
variable {s : Scale α} {v w : α → X → ℂ}

namespace Accurate

theorem size (hu : Datum s R u) (hv : Datum s R v)
    (h : Tiny (s.space X) (fun z => a z.1) (fun z => u z.1 z.2 - v z.1 z.2)) :
    Accurate s R a u v := ⟨hu.sub hv,(hu.sub hv).tame.diff,h⟩

theorem left (h : Accurate s R a u v) (hw : Datum s R w) (ha : Late s a) :
    Accurate s R a (fun i x => w i x * u i x) (fun i x => w i x * v i x) := by
  have hd := h.data.mul hw
  have hr : Rapid s a (fun i x => (u i x - v i x) * w i x) :=
    ⟨hd.tame.diff,h.rapid.size.mul hw.tame.size (ha.space X)⟩
  exact ⟨hd.congr (.of_forall fun _ => by ring),hr.congr (.of_forall fun _ => by ring)⟩

theorem divide (h : Accurate s R a u v) {c : ℂ} (hc : c.im = 0) (ha : Late s a) :
    Accurate s R a (fun i x => u i x / c) (fun i x => v i x / c) :=
  (h.left (Datum.const (c := c⁻¹) (by simp [Complex.inv_im,hc])) ha).point fun _ _ => by ring

theorem spatial [FiniteDimensional ℂ X] (h : Accurate s R a u v) (he : e ∈ R)
    (ha : Late s a) (hu : Datum s R u) :
    Accurate s R a (fun i => Jets.D e (u i)) (fun i => Jets.D e (v i)) := by
  have hv := h.symm.datum hu
  have hd : ∀ᶠ z in (s.space X).l, Jets.D e (fun x => u z.1 x - v z.1 x) z.2 =
      Jets.D e (u z.1) z.2 - Jets.D e (v z.1) z.2 := by
    filter_upwards [hu.tame.localFn,hv.tame.localFn] with z h₁ h₂
    exact (Jets.D_sub e h₁ h₂).self_of_nhds
  exact ⟨(h.data.spatial he).congr hd,(h.rapid.derivative ha e).congr hd⟩

theorem strip_left (h : Accurate s R a u v) (h' : ∀ᶠ z in (s.space X).l,
    u z.1 z.2 = w z.1 z.2) : Accurate s R a w v :=
  h.congr (h'.mono fun _ he => congrArg (· - _) he)

theorem strip_right (h : Accurate s R a u v) (h' : ∀ᶠ z in (s.space X).l,
    v z.1 z.2 = w z.1 z.2) : Accurate s R a u w :=
  h.congr (h'.mono fun _ he => congrArg (_ - ·) he)

end Accurate

end
end Tidal.Strip
