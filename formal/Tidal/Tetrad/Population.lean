import Tidal.Tetrad.Clock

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

def Observations (s : Model) (r : Reference) (C : ℝ) (μ q : Plane) :=
  ∀ L, ∃ A ≥ L, ∃ d ≥ max L 1, ∃ y, ∃ b : Letter.Logbook A C y,
    Excerpt r.o (angle s r μ q) (velocity s r μ q) d b ∧
    Timed s r μ q b.a d ∧ (Fast s μ q → Balanced s r μ q b d)

theorem away (h : Radial s r) (hs : Survey r.o C)
    (hp : sin (r.angle (endPlane s μ q 0)) ≠ 0) : Observations s r C μ q := by
  obtain ⟨_,hw⟩ := travel hs
  have hv : Particle.Geodesic r.o (angle s r μ q) (velocity s r μ q) := (h.flight μ q).projects
  have ha : Tendsto (angle s r μ q) atTop (𝓝 (r.angle (endPlane s μ q 0))) := by
    have he := hw.arrives (Transport.mark r μ) (inject s r μ q)
    rw [h.terminal_pair hw] at he
    exact tendsto_pi_nhds.mp he 0
  have hh := half_pos (abs_pos.mpr hp)
  have ht := (continuous_sin.continuousAt.tendsto.comp ha).abs
  intro L
  obtain ⟨A,hA,d,hd,y,b,f⟩ := hs.off_poles hv hh
    ((ht.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hp)))).mono fun _ hi => hi.le) L
  exact ⟨A,hA,d,hd,y,b,f,timer h hw f,fun hf => records h hw hf f⟩

def Typical (s : Model) (r : Reference) (C : ℝ) (μ q : Plane) :=
  Axial s r μ q ∧ Fast s μ q ∧ Observations s r C μ q

theorem typical (h : Radial s r) (hs : Survey r.o C) (hc : Transport.Clear s r μ q) :
    Typical s r C μ q :=
  ⟨h.axial hc.1,Or.inr (Or.inr hc.1),away h hs hc.2⟩

theorem plane (h : Radial s r) (hs : Survey r.o C) (μ : Plane) :
    ∀ᵐ q ∂volume, Typical s r C μ q := by
  obtain ⟨_,hw⟩ := travel hs
  exact (h.clear_plane hw μ).mono fun _ hc => typical h hs hc

theorem full (h : Radial s r) (hs : Survey r.o C) :
    ∀ᵐ z : Space ∂volume, Typical s r C z.1.1 z.1.2 := by
  obtain ⟨_,hw⟩ := travel hs
  exact (h.clear hw).mono fun _ hc => typical h hs hc

end
end Tidal.Tetrad
