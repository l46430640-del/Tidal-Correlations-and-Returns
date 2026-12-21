import Tidal.Tetrad.Threshold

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

open Readout (amount)

include f

theorem shift_budget (hc : Room (era r d b) fees) :
    Tendsto (fun i => amount b.area fees i/amount (era r d b) fees i) atTop (𝓝 1) := by
  have hl := (hc.top.const_div_atTop (2*r.κ)).const_sub 1
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [hc.top.eventually (eventually_gt_atTop 0)] with i hi
  rw [← div_self hi.ne',← sub_div]
  congr 1
  rw [amount,amount,era_eq f]
  ring

theorem shift_era :
    Tendsto (fun i => b.area i/era r d b i) atTop (𝓝 1) := by
  have hl := ((era_late f).const_div_atTop r.κ).const_sub 1
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [(era_late f).eventually (eventually_gt_atTop 0)] with i hi
  rw [← div_self hi.ne',← sub_div,era_eq f,add_sub_cancel_right]

include h hw hr hd
variable (hf : Fast s μ q)
include hf

theorem fee_ratio (hc : Room (era r d b) fees) :
    Tendsto (fun i => amount (stamps data) fees i/amount (era r d b) fees i)
      atTop (𝓝 1) := by
  obtain ⟨g,p⟩ := realize b
  obtain ⟨R,hm,hy,_⟩ := quoted f h hr p
  obtain ⟨c,hc'⟩ := branch h hw f
  have hh := (margin_iff f).mp hc
  rw [Readout.same_years hd,← hy]
  exact Readout.factor (V := amount (Readout.clock R) fees)
    (Readout.room_iff.mpr hh).top
    (Readout.budget_limit p (hc'.mpr hf) (scaled_ne (factor_pos s r)) hm (.inr hh))
    (shift_budget f hc)

theorem price (hc : Room (stamps data) fees) :
    let m := Readout.choose (stamps data) fees
    b.Ahead (signal data) m ∧
    Tendsto (fun i => m i/amount (era r d b) fees i) atTop (𝓝 1) := by
  have ht := extract f h hw hr hd (.inr hc) one_pos
  have he : amount_of data fees =ᶠ[atTop] Readout.choose (stamps data) fees := by
    filter_upwards [ht] with i hi
    rw [amount_of,if_pos (hi.2.branch.mpr hf)]
  have hh := fee_ratio f h hw hr hd hf ((fee_iff f h hw hr hd hf).mp hc)
  exact ⟨Readout.ahead_congr (decoded f h hw hr hd hc).2.1 .rfl he,
    Readout.factor (V := Readout.choose (stamps data) fees)
      hc.top (Readout.adaptive hc one_pos).2 hh⟩

end
end Tidal.Tetrad
