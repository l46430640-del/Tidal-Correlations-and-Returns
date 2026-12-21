import Tidal.Readout.Calendar

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

variable {d : ℕ → Reading}

variable (p : Actual g b) (hr : Measured g b 1 τ L P)
  (hd : ∀ i, (d i).From (P i)) (hm : moving b.a.o c (b.θ 0) b.start)
include p hr hd hm

theorem read_budget : Room (stamps d) L ↔ b.Within L := by
  rw [same_years hd]
  exact iff_budget p hm one_ne_zero hr

/-- A single set of five real readings gives both times, the branch and
both maximal forecasts, with a changing noise quotation and changing axes. -/
theorem rapid (hx : Watch.Typical x) (h : Room (stamps d) L ∨ b.Within L) :
    let m := choose (stamps d) L
    (∀ D > 0, ∀ᶠ i in atTop, Times b i (τ i) D (d i) ∧ (d i).fast) ∧
      b.Ahead (signal d) m ∧
      Tendsto (fun i => m i/amount b.area L i) atTop (𝓝 1) ∧
      Tendsto (fun i => common Watch.future (signal d i) (exp (-m i))/amount b.area L i)
        atTop (𝓝 (1/Entropy.h)) ∧
      Tendsto (fun i => common digit (signal d i) (exp (-m i))/amount b.area L i)
        atTop (𝓝 (1/Entropy.h)) := by
  have hw := h.elim (read_budget p hr hd hm).mp id
  have he := (phase_eq p hr (.inl hw) hd).symm
  have hs := automatic p hx hm one_ne_zero hr (.inr hw)
  dsimp only
  rw [same_years hd]
  refine ⟨?_,ahead_congr hs.ahead he .rfl,hs.rate,hs.bits.congr' ?_,hs.counts.congr' ?_⟩
  · intro D hD
    filter_upwards [both_clocks p hr (.inl hw) hd c hD] with i hi using ⟨hi.1,hi.2.mpr hm⟩
  · filter_upwards [he] with i hi
    rw [hi]
  filter_upwards [he] with i hi
  rw [hi]

end
end Tidal.Readout
