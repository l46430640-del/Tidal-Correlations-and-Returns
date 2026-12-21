import Tidal.Tetrad.Powers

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
variable {n : ℕ} {k : ℝ}

include f h hw hr hd

theorem snapshot (hf : Fast s μ q)
    (he : ∀ᶠ i in atTop, fees i ≤ k*log (era r d b i)^(n+1)) :
    let m := Snapshot.budget n ∘ stamps data
    b.Ahead (signal data) m ∧
    Tendsto (fun i => common Watch.future (signal data i) (exp (-m i))/era r d b i)
      atTop (𝓝 (2/Entropy.h)) ∧
    Tendsto (fun i => common digit (signal data i) (exp (-m i))/era r d b i)
      atTop (𝓝 (2/Entropy.h)) := by
  have ht : Room (era r d b) fees := by
    apply margin_below f one_lt_two
    filter_upwards [he,(era_late f).eventually (Selection.log_dominated (n+1) k)] with i hi hh
    rw [one_mul]
    exact hi.trans hh
  have hy := allowance f h hr hd (observable f h hw hr hd ht)
  obtain ⟨g,p⟩ := realize b
  obtain ⟨R,hm,hu,_⟩ := quoted f h hr p
  obtain ⟨c,hc⟩ := branch h hw f
  obtain ⟨K,hk,hl⟩ := Readout.closeness p (hc.mpr hf) (scaled_ne (factor_pos s r)) hm
    (.inr ((margin_iff f).mp ht))
  have ha : b.Full (Snapshot.budget n ∘ stamps data) := by
    rw [Readout.same_years hd,← hu]
    exact b.automatic n hk hl
  obtain ⟨J,hj,hh⟩ := guard_digit f h hw hr hd hf
  have hw' := Logbook.range ha (hh (b.full_precision ha) (fee_powers f hy he hj))
  dsimp only
  refine ⟨hw'.forecast,Readout.factor (V := fun i => common Watch.future (signal data i)
    (exp (-(Snapshot.budget n ∘ stamps data) i))) b.area_top hw'.bits (shift_era f),?_⟩
  exact Readout.factor (V := fun i => common digit (signal data i)
    (exp (-(Snapshot.budget n ∘ stamps data) i))) b.area_top hw'.lengths (shift_era f)

end
end Tidal.Tetrad
