import Tidal.Tetrad.Allowance
import Tidal.Plateau.Quiet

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

open Letter
variable {g : Weaver.Metric} {W P : Mat} {σ D ε c : ℝ}

open Optics

variable {τ z σ₀ : ℝ}
variable (f : Excerpt r.o (angle s r μ q) (velocity s r μ q) d b)

variable (h : Radial s r) (hw : Optical.Travel r.o l)


/-- The radial field in the original area coordinates. -/
def intensity (s : Model) (T x : ℝ) := (s.g.density (T,x) * s.D (T,x))^2

theorem intensity_eq (h : Radial s r) (ht : 0 ≤ t) (x : ℝ) :
    intensity s (r.clock t) x = r.o.φ t := by
  change (s.g.density (r.site t x)*s.D (r.site t x))^2 = _
  have ha := h.zero.le.trans ht
  rw [(h.copy ht x).density,(h.copy ht x).twist,mul_div_cancel₀ _ (r.o.npos ha).ne',
    sq_sqrt (r.o.φpos ha).le]

include f h in
theorem intensity_at (ht : 0 ≤ t) (x : ℝ) :
    intensity s (date r d t) x = b.a.o.φ t := by
  rw [date,intensity_eq h (add_nonneg ht f.starts.time)]
  exact congrArg Particle.Sky.φ (f.starts.sky ht).symm

open Cost
theorem Related.resolves (hn : Related K M N) (he : Resolves M A z L) (κ : ℝ) :
    Resolves N (A+κ) z (L+|log (K^2)| +|κ|) := by
  have hp := sq_pos_of_pos hn.1
  have ha := he.scale (scaled_ne hn.1)
  rw [norm_scale hn.1] at ha
  have hw : weight N = weight ((K:ℂ)^2 • M) := by
    rw [hn.distance,Optics.weight,Optics.weight,Precision.power_smul,norm_scale hn.1,
      sqrt_mul (sq_nonneg _),sqrt_sq hp.le]
  have hc : Cost.clearance N = Cost.clearance ((K:ℂ)^2 • M) := by
    rw [hn.clearance,Readout.clearance_units (scaled_ne hn.1),norm_scale hn.1]
  refine ⟨hc.symm ▸ ha.valid,?_,?_⟩
  · rw [← sub_sub,Cost.area,hc]
    exact (abs_sub _ _).trans (add_le_add_left ha.clock _)
  rw [twist,hc,hw]
  exact ha.field.trans (le_add_of_nonneg_right (abs_nonneg _))

theorem Related.quiet (hn : Related K M N) (he : Quiet M A z L) (κ : ℝ) :
    Quiet N (A+κ) z (L+|log (K^2)| +4*|κ|) := by
  have hp := sq_pos_of_pos hn.1
  have hd : Precision.radius N = Precision.radius M := hn.precision.exactRadius
  rw [Quiet,hd,hn.clearance,log_mul hp.ne' he.2.2.1.ne']
  refine ⟨he.1,by linarith only [he.2.1,abs_nonneg (log (K^2)),abs_nonneg κ],
    mul_pos hp he.2.2.1,?_⟩
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp he.2.2.2
  constructor <;> linarith only [h₁,h₂,le_abs_self κ,neg_le_abs κ,
    le_abs_self (log (K^2)),neg_le_abs (log (K^2))]

end
end Tidal.Tetrad
