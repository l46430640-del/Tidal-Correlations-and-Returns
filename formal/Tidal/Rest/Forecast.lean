import Tidal.Rest.Single

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-- Both readings with the accuracy at the measured event.
The inverse squared boost tends to either zero or one. -/
structure Forecast {ι : Type} (l : Filter ι) (T : ι → ℝ) (W : ι → Mat)
    (left interval : ι → ℝ) (fast : Prop) : Prop where
  regular : ∀ᶠ i in l, usable (W i) ∧ (fast ↔ 2 ≤ gain (W i))
  inverse : Accurate l T (fun i => 1/gain (W i) - (if fast then 0 else 1) + 1)
  future : Accurate l T (fun i => time (W i)/left i)
  next : Accurate l T (fun i => time (W i)/interval i)

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {δ : ℝ} {H P h : s.K}
variable {b : Train} {C c : ℝ} {j : ι → ℕ} {l : Filter ι}
variable {p : ℝ → Plane} {fast : Prop}

def Prediction (l : Filter ι) (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity)
    (t u : ι → ℝ) (fast : Prop) :=
  Forecast l (fun i => o.T (t i)) (fun i => matrix o θ v (t i))
    (fun i => Duration.left o θ v (t i))
    (fun i => proper o θ v (u i) - proper o θ v (t i)) fast

theorem collect (r : Series b p C δ l j t)
    (h : ∀ s : Scale ι, ↑s.u ≤ l → Visit s b j t C → Test s b.o θ v t u fast) :
    Prediction l b.o θ v t u fast := by
  refine ⟨ultra fun w hw =>
    (h _ hw (visit ((forward r.late).mono_left hw) (r.wide.filter_mono hw))).1,
    accurate (forward r.late) r.wide fun s hw v => ?_,
    accurate (forward r.late) r.wide fun s hw v => (h s hw v).2.2.1,
    accurate (forward r.late) r.wide fun s hw v => (h s hw v).2.2.2⟩
  simp only [add_sub_cancel_right]
  exact (h s hw v).2.1

theorem geodesic (hv : Geodesic b.o θ v)
    (r : Series b (Particle.reduce b.o θ v) C δ l j t)
    (hu : ∀ᶠ i in l, crest b (j i) ≤ u i) (c : ℝ) :
    Prediction l b.o θ v t u (moving b.o c (θ 0) (v 0)) := by
  apply collect r
  intro s hw hr
  refine automatic (falling hv) hr (r.event.filter_mono hw) fun low he => ?_
  exact any_geodesic r.controlled.tail hv hr he
    (δ := δ) ⟨r.positive,r.buffer.filter_mono hw⟩ (hu.filter_mono hw) c

theorem normal {x : ℝ} (hz : b.o.a = 0)
    (r : Series b (fun _ => ![x,0]) C δ l j t) (hu : ∀ᶠ i in l, crest b (j i) ≤ u i) :
    Prediction l b.o (fun _ => x) (fun _ => still) t u False := by
  apply collect r
  intro s hw hr
  refine automatic (normal_clock hz _) hr (r.event.filter_mono hw) fun low he => ?_
  exact rest (stationary hz x) hr he (δ := δ)
    ⟨r.positive,r.buffer.filter_mono hw⟩ (hu.filter_mono hw)

end
end Tidal.Rest
