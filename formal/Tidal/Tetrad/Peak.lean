import Tidal.Tetrad.Calibration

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

def crossing (s : Model) (γ : ℝ → ℝ) (T : ℝ) := Generic.lower (s.index (T,γ T))

theorem encounter (h : Radial s r) (f : Later r.o a.o d) (ht : 0 ≤ t) (γ : ℝ → ℝ) :
    crossing s γ (date r d t) ↔ passage (body a (view r d γ) t) := by
  have hc := h.copy (add_nonneg ht f.time) (γ (date r d t))
  change Generic.lower (s.index (r.site (t+d) (γ (date r d t)))) ↔ _
  rw [hc.index,Reference.polar,Reference.ell,physical_index (pose_valid hc.1 _) (lapse_pos hc.1 _),body,f.pose ht]
  rfl

structure Peaks (s : Model) (r : Reference) (a : Train) (i : ℕ) (d : ℝ) (γ : ℝ → ℝ)
    (x β : ℝ) (p n u : ℝ) : Prop where
  moving : p ∈ arc a i
  normal : n ∈ arc a i
  passage : u ∈ arc a i
  before : date r d p < date r d u
  localize : ∀ t ∈ arc a i,
    (IsLocalMax (size s γ) (date r d t) ↔ t = p) ∧
    (IsLocalMax (Replica.length s x) (date r d t) ↔ t = n) ∧
    (crossing s γ (date r d t) ↔ t = u)
  highest : ∀ t ∈ arc a i, t ≠ p → size s γ (date r d t) < size s γ (date r d p)
  delay : |date r d p-date r d n| ≤ |p-n| ∧ |p-n| ≤ exp (-(β*(a.T i+r.κ)))
  read : ∀ e, Ortho e →
    let M := s.rest (date r d p,γ (date r d p)) e
    Estimate a i (exp (-(β*(a.T i+r.κ)))) M ∧ Tests M (s.physical (date r d n,x))

theorem order (h : Radial s r) (f : Later r.o a.o d)
    (hp : Transits.Span a i (view r d γ) δ) (ht : t ∈ arc a i) :
    crossing s γ (date r d t) ↔ t = Transits.hit a (view r d γ) false i := by
  rw [encounter h f (f.start.ge.trans (active ht))]
  exact ⟨fun he => hp.unique (b := false) ⟨ht,he⟩ hp.negative,fun he => he.symm ▸ hp.negative.2⟩

end
end Tidal.Tetrad
