import Tidal.Instant.Accuracy

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! The same local measurement determines both times. The
interval estimate holds all the way back to the very first
turn after the event, not just at the next bit. -/

def Predicts {ι : Type} (l : Filter ι) (o : Orbit) (θ : ℝ → ℝ)
    (v : ℝ → Velocity) (t u : ι → ℝ) :=
  let f i := prediction (matrix o θ v (t i))
  let T i := o.T (t i)
  (∀ᶠ i in l, finite (matrix o θ v (t i))) ∧
    Accurate l T (fun i => f i/Duration.left o θ v (t i)) ∧
    Accurate l T (fun i => f i/(proper o θ v (u i)-proper o θ v (t i)))

variable {ι : Type} {s : Scale ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t u : ι → ℝ} {j : ι → ℕ} {l : Filter ι}

structure Series (b : Train) (p : ℝ → Plane) (C δ : ℝ)
    (l : Filter ι) (j : ι → ℕ) (t : ι → ℝ) : Prop where
  controlled : Controlled b C
  late : Tendsto (prev (fun _ => b) j) l atTop
  arc : ∀ᶠ i in l, t i ∈ Pulse.arc b (j i)
  positive : 0 < δ
  buffer : ∀ᶠ i in l, δ ≤ |sin (p (t i) 0)|
  event : ∀ᶠ i in l, Tides.event (sampleAt b p (t i))

namespace Series
variable (r : Series b p C δ l j t)
include r

theorem wide : ∀ᶠ i in l, Window b (j i) (t i) C :=
  locate (θ := fun i => p (t i) 0) (.of_forall fun _ => r.controlled) r.late r.arc
    r.positive r.buffer r.event

theorem late_time : Tendsto (fun i => b.o.T (t i)) l atTop :=
  (current_area (forward r.late) r.wide).1

theorem equal (p₀ : Traveller b.o a p C) :
    Accurate l (fun i => b.o.T (t i)) (fun i => balance (imageAt b a p (t i))) :=
  accurate (forward r.late) r.wide fun _ hu v => v.power p₀ (r.event.filter_mono hu)

theorem estimate (p₀ : Traveller b.o a p C) (he : ∀ᶠ i in l, finish (sampleAt b p (t i)))
    (hu : ∀ᶠ i in l, crest b (j i) ≤ u i) :
    Predicts l b.o (fun x => p x 0) (Particle.velocity b.o a p) t u := by
  have h (s : Scale ι) (hw : ↑s.u ≤ l) (v : Visit s b j t C) :=
    v.predict false p₀ (he.filter_mono hw) r.positive (r.buffer.filter_mono hw) (hu.filter_mono hw)
  refine ⟨ultra fun w hw =>
    (h _ hw (visit ((forward r.late).mono_left hw) (r.wide.filter_mono hw))).1,
    accurate (forward r.late) r.wide fun s hw v => (h s hw v).2.2.1,
    accurate (forward r.late) r.wide fun s hw v => (h s hw v).2.2.2⟩

end Series

theorem Predicts.tends {θ : ℝ → ℝ} {v : ℝ → Velocity} {o : Orbit}
    (h : Predicts l o θ v t u) (ht : Tendsto (fun i => o.T (t i)) l atTop) :
    Tendsto (fun i => prediction (matrix o θ v (t i))/Duration.left o θ v (t i)) l (𝓝 1) ∧
    Tendsto (fun i => prediction (matrix o θ v (t i))/
      (proper o θ v (u i)-proper o θ v (t i))) l (𝓝 1) :=
  ⟨h.2.1.tends ht,h.2.2.tends ht⟩

end
end Tidal.Instant
