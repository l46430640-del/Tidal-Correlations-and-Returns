import Tidal.Tetrad.Survey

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

def Equal (s : Model) (μ q : Plane) (T : ℝ) :=
  ∀ e, Attached s μ q T e → |Optics.balance (reading s μ q T e)-1| ≤ Belt.error T

theorem equal (h : Radial s r) (ht : 0 ≤ t)
    (h₀ : Belt.exactPower r.o (angle s r μ q) (velocity s r μ q) r.κ t) :
    Equal s μ q (r.clock t) := by
  intro e he
  rw [(attached h ht he).balance]
  exact h₀

/-- A common choice of the late sweeps works for all momenta and all
frames. The first sweep with this accuracy can depend on the launch. -/
theorem central (h : Radial s r) (hs : Survey r.o C) (L : ℝ) :
    ∃ d ≥ L, ∃ a : Train, Later r.o a.o d ∧ Controlled a C ∧
      (∃ b > 0, ∀ᶠ i in atTop, b*(a.T i+r.κ)/log (a.T i+r.κ)^5 ≤ Belt.radius a i r.κ) ∧
      ∀ μ q, Fast s μ q → ∀ᶠ i in atTop, ∀ t ∈ arc a i, |a.o.s t| ≤ Belt.radius a i r.κ →
        Equal s μ q (r.clock (t+d)) := by
  obtain ⟨_,hw⟩ := travel hs
  obtain ⟨d,hd,a,f,ha,h₁⟩ := Belt.simultaneous hs L r.κ
  refine ⟨d,hd,a,f,ha,Belt.growing ha _,fun μ q hm => ?_⟩
  filter_upwards [h₁ _ _ ((launched h hw μ q).mpr hm)] with i hi t ht hb
  exact equal h (add_nonneg (f.start.ge.trans (active ht)) f.time) (hi t ht hb)

def Balanced (s : Model) (r : Reference) (μ q : Plane) (b : Letter.Logbook A C y) (d : ℝ) :=
  (∀ᶠ i in atTop, Equal s μ q (r.clock (MotionPeak.peak b.a b.θ i+d)) ∧
      Equal s μ q (r.clock (b.w.hit i+d)) ∧
      ∀ t ∈ arc b.a i, |b.a.o.s t| ≤ Belt.radius b.a i r.κ →
        Equal s μ q (r.clock (t+d))) ∧
    ∀ᶠ i in atTop, ∀ t ∈ Icc (b.w.hit (b.j i)) (b.w.bit i), Equal s μ q (r.clock (t+d))

theorem records (h : Radial s r) (hw : Optical.Travel r.o l) (hf : Fast s μ q)
    (f : Excerpt r.o (angle s r μ q) (velocity s r μ q) d b) :
    Balanced s r μ q b d := by
  obtain ⟨_,hc⟩ := branch h hw f
  obtain ⟨ha,hb⟩ := Belt.measured f (hc.mpr hf) r.κ
  have ht {t : ℝ} (ht : b.a.o.a ≤ t) := add_nonneg (f.starts.start.ge.trans ht) f.starts.time
  constructor
  · filter_upwards [ha] with i hi
    exact ⟨equal h (ht (active (MotionPeak.inside ..))) hi.1,
      equal h (ht (active (b.record.hitArc i))) hi.2.1,
      fun t hu hx => equal h (ht (active hu)) (hi.2.2 t hu hx)⟩
  filter_upwards [hb] with i hi t hu
  exact equal h (ht ((active (b.record.hitArc _)).trans hu.1)) (hi t hu)

end
end Tidal.Tetrad
