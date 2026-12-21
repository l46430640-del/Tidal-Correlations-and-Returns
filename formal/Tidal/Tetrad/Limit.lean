import Tidal.Tetrad.Sweep
import Tidal.MotionPeak.Drift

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

def limit (s : Model) (μ q : Plane) := endPlane s μ q 0

theorem limit_eq (h : Radial s r) (hw : Optical.Travel r.o l) (μ q : Plane) :
    Tendsto (FreeFall.track s μ q) atTop (𝓝 (limit s μ q)) :=
  tendsto_pi_nhds.mp (h.plane hw μ q) 0

theorem arrives (h : Radial s r) (hw : Optical.Travel r.o l) (d : ℝ) (μ q : Plane) :
    Tendsto (view r d (FreeFall.track s μ q)) atTop (𝓝 (r.angle (limit s μ q))) :=
  (r.continuous.tendsto _).comp ((limit_eq h hw μ q).comp
    (r.late.comp (tendsto_atTop_add_const_right atTop d tendsto_id)))

theorem geodesic (h : Radial s r) (f : Later r.o a.o d) (μ q : Plane) :
    Particle.Geodesic a.o (view r d (FreeFall.track s μ q)) (tangentAt s μ q ∘ date r d) :=
  f.geodesic (h.geodesic μ q)

/-- The terminal label suffices for a velocity-independent start
of the angular estimates. -/
theorem uniform (ha : Controlled a C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ γ w, Particle.Geodesic a.o γ w →
      ∀ θ, 2*δ ≤ |sin θ| → Tendsto γ atTop (𝓝 θ) → ∀ t ∈ arc a i, δ ≤ |sin (γ t)| := by
  have he := (MotionPeak.small C).comp a.o.T_atTop
  filter_upwards [Transits.tail a (he.eventually_le_const hd)] with i hi γ w hv θ hh ht t hu
  obtain ⟨x,hx,h₁⟩ := MotionPeak.travel ha.tail hv.zero.le (fun _ hy => MotionPeak.angular hv hy)
  have hx' := tendsto_nhds_unique hx ht
  have h₂ := ((h₁ t (hv.zero.ge.trans (active hu))).1.trans (hi t hu))
  rw [hx'] at h₂
  have h₃ := (abs_sub_abs_le_abs_sub (sin θ) (sin (γ t))).trans (abs_sin_sub_sin_le ..)
  rw [abs_sub_comm θ] at h₃
  linarith only [h₂,h₃,hh]

theorem weaken (a : Train) (κ : ℝ) (h : β < η) :
    ∀ᶠ i in atTop, 2*exp (-(η*a.T i)) ≤ exp (-(β*(a.T i+κ))) := by
  filter_upwards [a.diverges.eventually (eventually_ge_atTop ((log 2+β*κ)/(η-β)))] with i hi
  rw [div_le_iff₀ (sub_pos.mpr h)] at hi
  rw [← exp_log (by norm_num : (0:ℝ)<2),← exp_add]
  exact exp_le_exp.mpr (by linarith only [hi])

end
end Tidal.Tetrad
