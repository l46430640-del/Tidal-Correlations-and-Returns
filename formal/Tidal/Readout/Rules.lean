import Tidal.Readout.Depth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

structure Lengths (b : Logbook A C x) (τ L : ℕ → ℝ) (P : ℕ → Mat) (M : ℕ → ℝ) : Prop where
  resolution : ∃ K > 0, Certified b τ K P
  ahead : b.Ahead (phase P) M
  rate : Tendsto (fun i => M i/amount b.area L i) atTop (𝓝 1)
  bits : Tendsto (fun i => common Watch.future (phase P i) (exp (-M i))/amount b.area L i)
    atTop (𝓝 (1/h))
  counts : Tendsto (fun i => common digit (phase P i) (exp (-M i))/amount b.area L i)
    atTop (𝓝 (1/h))

variable (p : Actual g b) (hx : Watch.Typical x)
  (hm : moving b.a.o c (b.θ 0) b.start) (ha : a ≠ 0)
include p hm ha hx

theorem at_cost :
    ∃ D > 0, ∀ {τ L P M}, Measured g b a τ L P →
      (Room (clock P) L ∨ b.Within L) → Uses D (clock P) L M →
      Lengths b τ L P M := by
  obtain ⟨K,hK,H⟩ := checked p hx hm ha
  refine ⟨loss K,positive hK,fun {τ L P M} h₀ h₁ h₂ => ?_⟩
  have hb := iff_budget p hm ha h₀
  have hu := (h₁.elim id hb.mpr).top
  have he := factor hu h₂.2 (budget_limit p hm ha h₀ h₁)
  have hp := capacity (h₁.elim hb.mp id) he
  obtain ⟨hd,hh⟩ := H h₀ hp h₂.1
  refine ⟨⟨K,hK,hd⟩,hh,he,?_,?_⟩
  · exact factor (V := fun i => common Watch.future (phase P i) (exp (-M i)))
      hp.top hh.bits he
  exact factor (V := fun i => common digit (phase P i) (exp (-M i)))
    hp.top hh.lengths he

/-- This selector uses no calibration constant or true event time. -/
theorem automatic (hr : Measured g b a τ L P)
    (h : Room (clock P) L ∨ b.Within L) :
    Lengths b τ L P (choose (clock P) L) := by
  obtain ⟨D,hD,hc⟩ := at_cost p hx hm ha
  exact hc hr h (adaptive (h.elim id (iff_budget p hm ha hr).mpr) hD)

theorem logarithmic :
    ∃ D > 0, ∀ {τ L P}, Measured g b a τ L P →
      (Room (clock P) L ∨ b.Within L) → Lengths b τ L P (fixed D (clock P) L) := by
  obtain ⟨D,hD,hc⟩ := at_cost p hx hm ha
  exact ⟨D,hD,fun {_ _ _} h₀ h => hc h₀ h
    (calibrated (h.elim id (iff_budget p hm ha h₀).mpr) D)⟩

end
end Tidal.Readout
