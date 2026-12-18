import Tidal.Generic.Flight

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

open Particle Particle.Sky
variable {o w : Orbit} {s : ℝ} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t C : ℝ} {p : Plane} {m : Mark}
open Tides

/-! Using only the tidal matrix in the observer's own rest frame,
identify both sets of crossing times in the original coordinates. -/

def index (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity) (s : ℝ) :=
  special (Instant.matrix o θ v s)

def upper (z : ℂ) := z.im = 0 ∧ 1 < z.re
def lower (z : ℂ) := z.im = 0 ∧ z.re < 0

variable {A z r : ℝ} {b : Logbook A C z}

structure Excerpt (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity) (t : ℝ)
    (b : Logbook A C z) : Prop where
  typical : Standard z
  starts : Later o b.a.o t
  geodesic : Geodesic o θ v
  angle : b.θ = shift t θ
  velocity : b.v = shift t v

namespace Excerpt
variable (e : Excerpt o θ v t b)
include e

theorem left (hs : 0 ≤ s) :
    Duration.left b.a.o b.θ b.v s = Duration.left o θ v (s+t) := by
  rw [e.angle,e.velocity,e.starts.balance b.track.tail e.geodesic hs]

theorem matrix (hs : 0 ≤ s) : b.tide s = Instant.matrix o θ v (s+t) := by
  rw [Logbook.tide,e.angle,e.velocity,e.starts.matrix hs]

theorem sample (hs : 0 ≤ s) : index o θ v (s+t) = S (body b.a b.θ s) := by
  have hf := b.geodesic.zero.le.trans hs
  rw [index,← e.matrix hs]
  exact Boost.index (b.geodesic.unit s hs) (Frame.pose_valid hf _) (Frame.lapse_pos hf _)

theorem marker (hr : t ≤ r) :
    upper (index o θ v r) ↔ ∃ k, r = b.w.bit k + t := by
  have hs := sub_nonneg.mpr hr
  have he := e.sample hs
  rw [sub_add_cancel] at he
  constructor
  · intro hu
    rw [he] at hu
    obtain ⟨i,hi⟩ := Pulse.cover ((b.track.launch.trans b.geodesic.zero).le.trans hs)
    obtain ⟨k,_,hk⟩ := b.record.ends i _ ⟨hi,hu⟩
    exact ⟨k,sub_eq_iff_eq_add.mp hk⟩
  rintro ⟨k,rfl⟩
  rw [e.sample (b.geodesic.zero.ge.trans (b.w.start k))]
  exact (b.record.bit k).2

theorem pulse (hr : t ≤ r) :
    lower (index o θ v r) ↔ ∃ i, b.w.initial ≤ i ∧ r = b.w.hit i + t := by
  have hs := sub_nonneg.mpr hr
  have he := e.sample hs
  rw [sub_add_cancel] at he
  constructor
  · intro hu
    rw [he] at hu
    obtain ⟨i,hi⟩ := Pulse.cover ((b.track.launch.trans b.geodesic.zero).le.trans hs)
    obtain ⟨hi',he'⟩ := b.record.hits i _ ⟨hi,hu⟩
    exact ⟨i,hi',sub_eq_iff_eq_add.mp he'⟩
  rintro ⟨i,hi,rfl⟩
  rw [e.sample (b.geodesic.zero.ge.trans (b.w.begin i))]
  exact (b.record.hit i hi).2

theorem test (k : ℕ) : b.word k = true ↔ 27/2 < (index o θ v (b.w.bit k + t)).re := by
  rw [e.sample (b.geodesic.zero.ge.trans (b.w.start k))]
  exact decide_eq_true_iff

theorem reading (k : ℕ) : b.reading k = Ranks.decode (index o θ v (b.w.bit k+t)).re := by
  rw [e.sample (b.geodesic.zero.ge.trans (b.w.start k))]
  rfl

theorem invariant (hs : 0 ≤ s) :
    index o θ v s = S (Frame.pose o s (θ s)) :=
  have ha := e.geodesic.zero.le.trans hs
  Boost.index (e.geodesic.unit s hs) (Frame.pose_valid ha _) (Frame.lapse_pos ha _)

theorem transverse (hr : t ≤ r) (hp : 0 < r)
    (hz : lower (index o θ v r) ∨ upper (index o θ v r)) :
    ∃ d ≠ 0, HasDerivAt (fun u => (index o θ v u).im) d r := by
  have hs := sub_nonneg.mpr hr
  have ha := e.starts.zero.le.trans hp.le
  obtain ⟨i,hi⟩ := Pulse.cover ((b.track.launch.trans b.geodesic.zero).le.trans hs)
  obtain ⟨w,hw,hd⟩ := travels (a := b.a) b.geodesic (r-t) (Pulse.active hi)
  have hc := (b.track.full i).test.point _ _ _ hi ((b.track.full i).speed _ hi).1 hw
  have he : w = (v r).b/(v r).G := by
    have hg := HasDerivAt.unique hd (b.geodesic.angle _ (b.geodesic.zero.ge.trans (Pulse.active hi)))
    have hw' := mul_left_cancel₀ (b.a.o.rpos (Pulse.active hi)).ne' hg
    simpa only [e.velocity,shift,sub_add_cancel] using hw'
  rw [e.angle,shift,e.starts.pose hs,sub_add_cancel,he] at hc
  rw [e.invariant hp.le] at hz
  have hz' : Tides.event (Frame.pose o r (θ r)) := hz
  refine ⟨_,?_,(imag_deriv (dS ha (e.geodesic.angle _ hp.le) hc.1)).congr_of_eventuallyEq ?_⟩
  · rcases hc.2.1 (.inl hz') with h|h
    · exact right_ne_zero_of_mul h.2.1.ne'
    exact right_ne_zero_of_mul h.2.1.ne
  filter_upwards [lt_mem_nhds hp] with y hy
  exact congrArg Complex.im (e.invariant hy.le)

end Excerpt

end
end Tidal.Generic
