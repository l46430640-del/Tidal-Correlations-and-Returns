import Tidal.Tetrad.Extension
import Tidal.FreeFall.Strip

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

def destination (γ : ℝ → ℝ) := limUnder atTop γ

theorem complete_record (h : Radial s r) (hs : Survey r.o C)
    (hg : Falling s T γ w) (he : Tendsto γ atTop (𝓝 x)) (hx : sin (r.angle x) ≠ 0) :
    FreeFall.Complete s T γ w := by
  have hc : Records.Copies s r γ := (eventually_ge_atTop 0).mono fun _ ht => h.copy ht _
  have hv : Records.Causal s γ := (eventually_ge_atTop T).mono fun _ ht => (hg _ ht).speed
  obtain ⟨_,hp⟩ := Records.arrived hc hv he hx
  have hq := FreeFall.duration (s := {s with A := T}) (α := γ) (u := w) hg hs hc
  exact ⟨hq.1,Records.flight hs hp hc hq.2⟩

theorem arrivals (h : Radial s r) (hs : Survey r.o C) (hd : 0 < δ) :
    ∀ᶠ T in atTop, ∀ γ w, Falling s T γ w → 3*δ ≤ |sin (r.angle (γ T))| →
    Tendsto γ atTop (𝓝 (destination γ)) ∧ 2*δ ≤ |sin (r.angle (destination γ))| ∧
      FreeFall.Complete s T γ w := by
  obtain ⟨l,hw⟩ := travel hs
  filter_upwards [margin h hs hd,eventually_ge_atTop s.A] with T ht hT γ w hg hx
  obtain ⟨μ,q,he⟩ := extension h hs hT hg
  rw [(he T le_rfl).1] at hx
  have hb := (ht μ q hx).1
  have hy : Tendsto γ atTop (𝓝 (limit s μ q)) :=
    (limit_eq h hw μ q).congr' ((eventually_ge_atTop T).mono fun _ hu => (he _ hu).1.symm)
  rw [destination,hy.limUnder_eq]
  exact ⟨hy,hb,complete_record h hs hg hy (abs_pos.mp ((by positivity : 0 < 2*δ).trans_le hb))⟩

end
end Tidal.Tetrad
