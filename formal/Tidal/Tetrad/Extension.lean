import Tidal.Tetrad.Slice
import Tidal.Chronicles.Launch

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

variable {i : ℕ} {β δ η θ u : ℝ} {γ : ℝ → ℝ} {w : ℝ → Velocity}

def Falling (s : Model) (T : ℝ) (γ : ℝ → ℝ) (w : ℝ → Velocity) :=
  ∀ t ≥ T, FreeFall.Parallel s γ w t

theorem start {o : Orbit} (h : Radial s r) (f : Later r.o o d) (ht : T ≤ r.clock d)
    (hg : Falling s T γ w) :
    Particle.Geodesic o (view r d γ) (w ∘ date r d) :=
  FreeFall.geodesic f fun _ hu => FreeFall.local_law
    (hg _ (ht.trans (r.order.monotoneOn (h.zero.le.trans f.time)
      (h.zero.le.trans (f.time.trans hu)) hu))) (h.copy (f.time.trans hu) _)

theorem extension (h : Radial s r) (hs : Survey r.o C) (ht : s.A ≤ T)
    (hg : Falling s T γ w) :
    ∃ μ q, ∀ t ≥ T, γ t = FreeFall.track s μ q t ∧ w t = tangentAt s μ q t := by
  obtain ⟨μ,q,hγ,hw⟩ := slice h ht (γ T) (hg T le_rfl).1
  obtain ⟨o,f⟩ := Chronicles.from_time hs (h.nonneg T)
  have he := h.earlier ht
  have ha := start h f he.ge hg
  have hb := f.geodesic (h.geodesic μ q)
  refine ⟨μ,q,fun t hT => ?_⟩
  have hi : r.time T ≤ r.time t :=
    (r.order.le_iff_le (r.time_mem T) (r.time_mem t)).mp (by rw [he,h.earlier (ht.trans hT)]; exact hT)
  have hx := ha.unique 0 hb (by simp [view,date,Reference.line,he,hγ]) (by simp [date,he,hw]) (sub_nonneg.mpr hi)
  change r.angle (γ (r.clock (r.time t-r.time T+r.time T))) =
    r.angle (FreeFall.track s μ q (r.clock (r.time t-r.time T+r.time T))) ∧
    w (r.clock (r.time t-r.time T+r.time T)) =
    tangentAt s μ q (r.clock (r.time t-r.time T+r.time T)) at hx
  rw [sub_add_cancel,h.earlier (ht.trans hT)] at hx
  exact ⟨r.angle_order.injective hx.1,hx.2⟩

end
end Tidal.Tetrad
