import Tidal.Generic.Observers

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

open Shadow
variable {x : State} {C t δ σ l : ℝ} {u : Base} {a : Train}
  {θ : ℝ → ℝ} {v : ℝ → Particle.Velocity}

/-! Shifting the start of a record is a time translation of
the same geodesic. Keep track of the unscaled coframe lapse,
so the Weyl scale as well as the shape is identified. -/

structure Later (o w : Orbit) (t : ℝ) : Prop where
  zero : o.a = 0
  start : w.a = 0
  time : 0 ≤ t
  origin : chart w 0 = flow t (chart o 0)

variable {o w : Orbit} {s : ℝ}

theorem Checkpoint.later (h : Checkpoint x C δ t u σ l a)
    (h0 : o.a = 0) (hx : chart o 0 = x) : Later o a.o t :=
  ⟨h0,h.launch.start,zero_le_one.trans h.after,by rw [hx,h.same,h.launch.chart_zero]⟩

namespace Later

variable (h : Later o w t)
include h

theorem translate (hs : 0 ≤ s) : chart w s = chart o (s+t) := by
  rw [← Flux.path h.start rfl hs,← Flux.path h.zero rfl (add_nonneg hs h.time),
    flow_add _ hs h.time,h.origin]

theorem sky (hs : 0 ≤ s) : Particle.back w s = Particle.back o (s+t) := by
  rw [← Particle.Sky.from_chart (h.start.le.trans hs),h.translate hs,
    Particle.Sky.from_chart (h.zero.le.trans (add_nonneg hs h.time))]

theorem area (hs : 0 ≤ s) : w.R s = o.R (s+t) :=
  congrArg Particle.Sky.R (h.sky hs)

theorem lapse (hs : 0 ≤ s) (x : ℝ) : Frame.lapse w s x = Frame.lapse o (s+t) x :=
  congrArg (fun b : Particle.Sky => b.R^2*√b.φ*Frame.root b.s x) (h.sky hs)

theorem pose (hs : 0 ≤ s) (x : ℝ) : Frame.pose w s x = Frame.pose o (s+t) x := by
  have hn : w.n s = o.n (s+t) := by
    rw [← chart_n (h.start.le.trans hs),h.translate hs,
      chart_n (h.zero.le.trans (add_nonneg hs h.time))]
  let p := fun b : Particle.Sky =>
    Frame.Polar.mk (w.n s) b.H (√b.φ) b.P b.J b.C (Frame.tilt b.s x) (Frame.spin b.s x)
  have he := congrArg p (h.sky hs)
  change Frame.pose w s x = Frame.Polar.mk (w.n s) _ _ _ _ _ _ _ at he
  rw [hn] at he
  exact he

theorem geodesic (hv : Particle.Geodesic o θ v) :
    Particle.Geodesic w (fun s => θ (s+t)) (fun s => v (s+t)) := by
  refine ⟨h.start,fun _ hs => hv.unit _ (add_nonneg hs h.time),?_,?_⟩
  · intro s hs
    rw [h.area hs]
    exact (hv.angle _ (add_nonneg hs h.time)).comp_add_const s t
  intro s hs i
  rw [h.pose hs]
  exact (hv.law _ (add_nonneg hs h.time) i).comp_add_const s t

end Later

end
end Tidal.Generic
