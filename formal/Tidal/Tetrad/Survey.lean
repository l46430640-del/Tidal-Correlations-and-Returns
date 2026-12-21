import Tidal.Tetrad.Launch
import Tidal.Uniqueness.Injective
import Tidal.Returns.Statistics

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

open Shadow Pulse Generic
variable {a : Train} {A y : ℝ} {b : Letter.Logbook A C y}

theorem radial {o : Orbit} {κ c θ : ℝ} (h : Returns.Initial s o κ c θ) (hs : Survey o C) :
    Radial s (Returns.base o κ c θ) := by
  exact ⟨hs.zero,by rw [← hs.zero]; exact h.time,h.period,rfl,Returns.represents h.radial⟩

theorem speed {o : Orbit} (hs : Survey o C) : Uniqueness.Light o 1 := by
  obtain ⟨d,_,_,_,a,_,_,g⟩ := checkpoint hs.returns one_pos 0
  have e := g.later hs.zero rfl
  have hb := Uniqueness.light_of_tail g.control.tail
  refine ⟨le_rfl,?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop (-d) tendsto_id).eventually hb.rate,
    eventually_ge_atTop d] with t ht hu
  have hx := sub_nonneg.mpr hu
  have he := e.translate hx
  have hh := congrFun he 0
  change a.o.T (t-d) = o.T (t-d+d) at hh
  have hn : a.o.n (t-d) = o.n (t-d+d) := by
    rw [← Flux.chart_n (e.start.le.trans hx),he,
      Flux.chart_n (e.zero.le.trans (add_nonneg hx e.time))]
  rw [sub_add_cancel] at hh hn
  change exp (-(a.o.T (t+-d)/2)) ≤ 1*a.o.n (t+-d) at ht
  rwa [← sub_eq_add_neg,hh,hn] at ht

theorem travel {o : Orbit} (hs : Survey o C) : ∃ l, Optical.Travel o l := by
  obtain ⟨l,h⟩ := (speed hs).travel hs.zero
  exact ⟨l,hs.zero,h⟩

theorem motion {o w : Orbit} (e : Later o w d) (ht : Data.Tail w C)
    (m : Particle.Mark) (p : Plane) :
    ∃ c, Instant.moving w c (Particle.path o m p d 0)
      (Particle.velocity o m (Particle.path o m p) d) ↔ Belt.launched o m p := by
  let c := m.c+2*w.h w.a
  have he : Particle.mark w c m.m m.k = m := by simp [Particle.mark,c]
  have hx := e.endpoint_shift (m := m) ht p
  have hf := Instant.moving_of e.start c m.m m.k (Particle.path o m p d)
  rw [he,hx,e.frame m le_rfl,zero_add] at hf
  exact ⟨c,hf⟩

theorem branch (h : Radial s r) (hw : Optical.Travel r.o l)
    (f : Excerpt r.o (angle s r μ q) (velocity s r μ q) d b) :
    ∃ c, Instant.moving b.a.o c (b.θ 0) b.start ↔ Fast s μ q := by
  obtain ⟨c,hc⟩ := motion f.starts b.track.tail (Transport.mark r μ) (inject s r μ q)
  refine ⟨c,?_⟩
  rw [Letter.Logbook.start,f.angle,f.velocity,Generic.shift,Generic.shift,zero_add]
  exact hc.trans (launched h hw μ q)

end
end Tidal.Tetrad
