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

variable (h : Radial s r) (f : Excerpt r.o (angle s r μ q) (velocity s r μ q) d b)
include h f

theorem cuts (ht : d ≤ t) (he : Attached s μ q (r.clock t) e) :
    let z := special (reading s μ q (r.clock t) e)
    (Generic.upper z ↔ ∃ i, t = b.w.bit i+d) ∧
      (Generic.lower z ↔ ∃ i, b.w.initial ≤ i ∧ t = b.w.hit i+d) := by
  have hx := (attached h (f.starts.time.trans ht) he).cuts
  exact ⟨hx.2.trans (f.marker ht),hx.1.trans (f.pulse ht)⟩

theorem decode (i : ℕ) (he : Attached s μ q (r.clock (b.w.bit i+d)) e) :
    let z := special (reading s μ q (r.clock (b.w.bit i+d)) e)
    b.reading i = Ranks.decode z.re ∧ (b.word i = true ↔ 27/2 < z.re) := by
  have ht := add_nonneg (f.starts.start.ge.trans (b.w.start i)) f.starts.time
  have hx := (attached h ht he).parts.1
  dsimp only
  rw [hx]
  exact ⟨f.reading i,f.test i⟩

theorem events (ht : r.clock d ≤ T) (he : Attached s μ q T e) :
    let z := special (reading s μ q T e)
    (Generic.upper z ↔ ∃ i, T = r.clock (b.w.bit i+d)) ∧
      (Generic.lower z ↔ ∃ i, b.w.initial ≤ i ∧ T = r.clock (b.w.hit i+d)) := by
  have hT := h.earlier ((h.after f.starts.time).trans ht)
  have hu : d ≤ r.time T :=
    (r.order.le_iff_le (h.zero.le.trans f.starts.time) (r.time_mem T)).mp (by rwa [hT])
  have eq (u : ℝ) (hu : b.a.o.a ≤ u) : r.time T = u+d ↔ T = r.clock (u+d) := by
    rw [← r.order.eq_iff_eq (r.time_mem T)
      (h.zero.le.trans (add_nonneg (f.starts.start.ge.trans hu) f.starts.time)),hT]
  have hx := cuts h f hu (show Attached s μ q (r.clock (r.time T)) e by rwa [hT])
  rw [hT] at hx
  simp only [eq _ (b.w.start _),eq _ (b.w.begin _)] at hx
  exact hx

end
end Tidal.Tetrad
