import Tidal.Strip.Spatial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {s : Scale α} {u v : α → X → ℂ}

/-- Analytic data real on the parameter subspace. -/
structure Datum (s : Scale α) (R : Submodule ℝ X) (u : α → X → ℂ) : Prop where
  tame : Tame s u
  real : ∀ᶠ z in (s.space X).l, z.2 ∈ R → (u z.1 z.2).im = 0

namespace Datum

theorem const {c : ℂ} (hc : c.im = 0) : Datum s R (fun _ _ => c) :=
  ⟨.const _ _,.of_forall fun _ _ => hc⟩

theorem fixed {a : α → ℝ} (ha : Bounds.Bounded s a) :
    Datum s R (fun i _ => (a i:ℂ)) := by
  obtain ⟨b,hb⟩ := ha
  exact ⟨Tame.fixed _ ⟨b,hb.mono fun _ hi => by rwa [Complex.norm_real]⟩,
    .of_forall fun _ _ => rfl⟩

theorem add (hu : Datum s R u) (hv : Datum s R v) :
    Datum s R (fun i x => u i x + v i x) :=
  ⟨hu.tame.add hv.tame,(hu.real.and hv.real).mono fun _ h hr => by simp [h.1 hr,h.2 hr]⟩

theorem sub (hu : Datum s R u) (hv : Datum s R v) :
    Datum s R (fun i x => u i x - v i x) :=
  ⟨hu.tame.sub hv.tame,(hu.real.and hv.real).mono fun _ h hr => by simp [h.1 hr,h.2 hr]⟩

theorem mul (hu : Datum s R u) (hv : Datum s R v) :
    Datum s R (fun i x => u i x * v i x) :=
  ⟨hu.tame.mul hv.tame,(hu.real.and hv.real).mono fun _ h hr => by simp [h.1 hr,h.2 hr]⟩

theorem div (hu : Datum s R u) (hv : Datum s R v) (hn : Away s (fun i => v i 0)) :
    Datum s R (fun i x => u i x / v i x) :=
  ⟨hu.tame.div hv.tame hn,(hu.real.and hv.real).mono fun _ h hr =>
    by simp [Complex.div_im,h.1 hr,h.2 hr]⟩

theorem neg (hu : Datum s R u) : Datum s R (fun i x => -u i x) :=
  ⟨hu.tame.neg,hu.real.mono fun _ h hr => by simp [h hr]⟩

theorem spatial [FiniteDimensional ℂ X] (hu : Datum s R u) (he : e ∈ R) :
    Datum s R (fun i => Jets.D e (u i)) := by
  refine ⟨hu.tame.spatial e,?_⟩
  filter_upwards [hu.tame.diff,Scale.uniform_near hu.real] with z hd hr hx
  exact real_direction hx he hd hr

theorem pull {β : Type*} {t : Scale β} {p : β → α} (hu : Datum s R u) (k : Over s t p) :
    Datum t R (fun i => u (p i)) :=
  ⟨hu.tame.pull k,(k.space X).tends.eventually hu.real⟩

theorem congr (hu : Datum s R u) (h : ∀ᶠ z in (s.space X).l, u z.1 z.2 = v z.1 z.2) :
    Datum s R v :=
  ⟨hu.tame.congr h,(hu.real.and h).mono fun _ hi hr => hi.2 ▸ hi.1 hr⟩

theorem mild (hu : Datum B.base R u) : Mild B R (fun z => u z.1) :=
  Mild.base hu.tame hu.real

end Datum

theorem Fast.at_time {a : α → ℝ} (hf : Fast B R f) (ha : ∀ᶠ i in B.base.l, a i ∈ B.times i) :
    Datum B.base R (fun i => f (i,a i)) ∧ Rapid B.base a (fun i => f (i,a i)) :=
  ⟨⟨hf.tame.pull (Band.at_time ha),((Band.at_time ha).space X).tends.eventually hf.1.real⟩,
    hf.rapid.pull (Band.at_time ha)⟩

end
end Tidal.Strip
