import Tidal.Tetrad.Floor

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

variable {dates fees precision : ℕ → ℝ} {data : ℕ → Readout.Reading} {reports adjusted : ℕ → Mat}

variable (hr : Quoted s r μ q d b dates fees reports)
  (hd : ∀ i, (data i).From (reports i))
open Readout (Room Bounded amount_of scale_of stamps signal)

include f h hw hr hd

theorem observable (hc : Room (era r d b) fees) : Room (stamps data) fees := by
  obtain ⟨K,hk,he⟩ := measured_floor f h hw hr hd hc
  have ht := era_late f
  have hy : Tendsto (stamps data) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro J
    filter_upwards [he,ht.eventually (Selection.log_dominated 1 K),
      ht.eventually (eventually_ge_atTop (2*J))] with i hi hd hu
    rw [pow_one] at hd
    linarith only [hd,hi,hu]
  intro J hj
  filter_upwards [he,hc (K+2*J) (by positivity),ht.eventually (eventually_ge_atTop 2),
    hy.eventually (eventually_ge_atTop 2),hy.eventually (Selection.log_dominated 1 J)]
    with i hi hh hu hv hd
  rw [Readout.unitCost,max_eq_right hu,Readout.amount] at hh
  rw [Readout.unitCost,max_eq_right hv,Readout.amount]
  rcases le_total (stamps data i) (2*era r d b i) with e|e
  · linarith only [hi,hh,mul_le_mul_of_nonneg_left (log_bounds hv hu e) hj.le]
  rw [pow_one] at hd
  linarith only [e,hd,hh,mul_nonneg (by positivity : 0 ≤ K+2*J)
    (log_nonneg (one_lt_two.le.trans hu))]

theorem fee_iff (hf : Fast s μ q) :
    Room (stamps data) fees ↔ Room (era r d b) fees := by
  obtain ⟨g,p⟩ := realize b
  obtain ⟨R,hm,hy,_⟩ := quoted f h hr p
  obtain ⟨c,hc⟩ := branch h hw f
  rw [Readout.same_years hd,← hy,margin_iff f]
  exact Readout.iff_budget p (hc.mpr hf) (scaled_ne (factor_pos s r)) hm

end
end Tidal.Tetrad
