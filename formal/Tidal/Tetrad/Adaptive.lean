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

variable {dates fees precision : ℕ → ℝ} {data : ℕ → Readout.Reading} {reports adjusted : ℕ → Mat}

variable (hr : Quoted s r μ q d b dates fees reports)
  (hd : ∀ i, (data i).From (reports i))
open Readout (Room Bounded amount_of scale_of stamps signal)

include f h hw hr hd

theorem extract (hc : b.Within fees ∨ Room (stamps data) fees) (hD : 0 < D) :
    ∀ᶠ i in atTop, Tilt.phase (reports i) = signal data i ∧
      Reading s r μ q b d i (dates i) D (signal data i+1) (data i).decode.duration (data i).fast := by
  obtain ⟨K,hk,ht⟩ := instrument f h hw hD
  filter_upwards [ht,permitted f h hr hd hc hk,hr] with i hi he hi'
  obtain ⟨e,ha,hb⟩ := he
  have hg := hi _ hi'.1 e ha _ hb
  have hq := hg.width.range.1
  rw [Readout.signal,(hd i).regular hq]
  refine ⟨(Readout.extracts hq).2.1.symm,?_⟩
  simp only [Readout.decode hq,Five.result,sub_add_cancel]
  exact hg

theorem decoded (hc : Room (stamps data) fees) :
    Watch.Precision (amount_of data fees) ∧ b.Ahead (signal data) (amount_of data fees) ∧
      Tendsto (fun i => amount_of data fees i / scale_of data fees i) atTop (𝓝 1) := by
  obtain ⟨g,p⟩ := realize b
  obtain ⟨R,hm,hy,hz⟩ := quoted f h hr p
  obtain ⟨_,hp⟩ := f.typical.exists_pair
  obtain ⟨c,hc'⟩ := branch h hw f
  have ht := extract f h hw hr hd (.inr hc) one_pos
  refine Readout.with_units (c := c) p hp.left (scaled_ne (factor_pos s r)) hm hc
    ((Readout.same_years hd).trans hy.symm) ?_ ?_
  · rw [hz]
    exact ht.mono fun _ hi => hi.1
  exact ht.mono fun _ hi => hi.2.branch.trans hc'.symm

open BianchiIX Entropy Watch Crossover

theorem simultaneous (hc : Room (stamps data) fees) :
    (∀ D > 0, ∀ᶠ i in atTop, Reading s r μ q b d i (dates i) D
      (signal data i+1) (data i).decode.duration (data i).fast) ∧
    b.Ahead (signal data) (amount_of data fees) ∧
    Tendsto (fun i => common Watch.future (signal data i) (exp (-amount_of data fees i)) /
      scale_of data fees i) atTop (𝓝 (1/Entropy.h)) ∧
    Tendsto (fun i => common digit (signal data i) (exp (-amount_of data fees i)) /
      scale_of data fees i) atTop (𝓝 (1/Entropy.h)) := by
  obtain ⟨hm,hb,hl⟩ := decoded f h hw hr hd hc
  refine ⟨fun _ hD => (extract f h hw hr hd (.inr hc) hD).mono fun _ hi => hi.2,hb,?_,?_⟩
  · exact Readout.factor (V := fun i => common Watch.future (signal data i)
      (exp (-amount_of data fees i))) hm.top hb.bits hl
  exact Readout.factor (V := fun i => common digit (signal data i)
    (exp (-amount_of data fees i))) hm.top hb.lengths hl

end
end Tidal.Tetrad
