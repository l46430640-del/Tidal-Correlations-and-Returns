import Tidal.Tetrad.Reserve
import Tidal.Tetrad.Price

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

open BianchiIX Entropy Watch Crossover
open Readout (amount)

include f h hw hr hd

theorem proportion (hf : Fast s μ q) (hz : z < 2)
    (he : Tendsto (fun i => fees i/era r d b i) atTop (𝓝 z)) :
    let m := Readout.choose (stamps data) fees
    b.Ahead (signal data) m ∧
    Tendsto (fun i => common Watch.future (signal data i) (exp (-m i))/era r d b i)
      atTop (𝓝 ((2-z)/Entropy.h)) ∧
    Tendsto (fun i => common digit (signal data i) (exp (-m i))/era r d b i)
      atTop (𝓝 ((2-z)/Entropy.h)) := by
  have ht := (era_late f).eventually (eventually_gt_atTop 0)
  obtain ⟨a,ha,hb⟩ := exists_between hz
  have hc := margin_below f hb (show ∀ᶠ i in atTop, fees i ≤ a*era r d b i by
    filter_upwards [he.eventually_lt_const ha,ht] with i hi hu using ((div_lt_iff₀ hu).mp hi).le)
  have hs := observable f h hw hr hd hc
  obtain ⟨hu,hr'⟩ := price f h hw hr hd hf hs
  let m := Readout.choose (stamps data) fees
  have hl : Tendsto (fun i => amount (era r d b) fees i/era r d b i) atTop (𝓝 (2-z)) := by
    apply (he.const_sub 2).congr'
    filter_upwards [ht] with i hi
    rw [amount,sub_div,mul_div_cancel_right₀ _ hi.ne']
  have hm := (Readout.sufficient_precision (allowance f h hr hd hs) hs).top
  have aux {V : ℕ → ℝ} (hh : Tendsto (fun i => V i/m i) atTop (𝓝 (1/Entropy.h))) :
      Tendsto (fun i => V i/era r d b i) atTop (𝓝 ((2-z)/Entropy.h)) := by
    have h' := (Readout.factor (V := V) hm hh hr').mul hl
    rw [show 1/Entropy.h*(2-z) = (2-z)/Entropy.h by ring] at h'
    apply h'.congr'
    filter_upwards [hc.top.eventually (eventually_gt_atTop 0)] with i hi using
      div_mul_div_cancel₀ hi.ne'
  exact ⟨hu,aux (V := fun i => common Watch.future (signal data i) (exp (-m i))) hu.bits,
    aux (V := fun i => common digit (signal data i) (exp (-m i))) hu.lengths⟩

end
end Tidal.Tetrad
