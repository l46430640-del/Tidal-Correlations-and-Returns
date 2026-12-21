import Tidal.Projection.Pole
import Tidal.Projection.Era
import Tidal.Tetrad.Instrument
import Tidal.Tetrad.Protection
import Tidal.Tetrad.Allowance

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


open Projection (Pole defect)
open scoped Matrix.Norms.Frobenius

theorem Related.defect_eq (hr : Related K M N) (fast : Prop) :
    defect N fast = defect M fast := by
  obtain ⟨hk,e,U,_,hu,rfl⟩ := hr
  change defect (Precision.reframe e U _) fast = _
  rw [Projection.defect_triad hu,Projection.defect_scale _ _ (scaled_ne hk)]

include f h hw

/-- A third order pole at every observation in the closed interval.
The same five real numbers give its limiting coefficient. -/
theorem pole :
    ∃ a > (0:ℝ), ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ R : Readout.Reading, R.From (reading s μ q T e) →
      Pole (reading s μ q T e) R (exp (-(a*Flux.Xi (era r d b i)))) := by
  obtain ⟨c,hc⟩ := branch h hw f
  obtain ⟨a,ha,hr⟩ := Projection.late b c r.κ
  obtain ⟨K,_,hj⟩ := instrument_five f h hw one_pos
  refine ⟨a,ha,?_⟩
  filter_upwards [hr,hj,stability f h,(Instant.xi_top.comp (era_late f)).eventually
    (eventually_gt_atTop 0)] with i hi hi' hs hx T ht e he R hd
  obtain ⟨_,_,⟨V,z,hz⟩,_⟩ := hs T ht e he
  have hb := (hi' T ht e he _ (.inl (by rw [sub_self,Precision.frobenius,norm_zero]; exact (exp_pos _).le)) R hd).branch
  apply Projection.pole hd hz (hs T ht e he).size
  · obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
    rw [← hT] at he
    have hm := matrix f h (b.dated hu) he
    rw [hT] at hm
    rw [hm.defect_eq,propext (hb.trans hc.symm),era_eq f]
    exact hi _ hu
  exact exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hx))

end
end Tidal.Tetrad
