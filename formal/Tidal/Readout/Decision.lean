import Tidal.Readout.Test

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

def Measured (g : Weaver.Metric) (b : Logbook A C x) (a : ℂ)
    (τ L : ℕ → ℝ) (P : ℕ → Mat) :=
  ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i) ∧ 0 ≤ L i ∧
    ∃ f : Axes b, weight (a • f.weyl g (τ i)-P i) ≤ exp (L i)

def phase (P : ℕ → Mat) := Tilt.phase ∘ P
def clock (P : ℕ → Mat) := Cost.area ∘ P

def Certified (b : Logbook A C x) (τ : ℕ → ℝ) (K : ℝ) (P : ℕ → Mat) :=
  ∀ᶠ i in atTop,
    Resolves (P i) (b.area i) (log (b.a.o.φ (b.parameter (τ i)))) (K*log (b.area i))

theorem checked (p : Actual g b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start) (ha : a ≠ 0) :
    ∃ K > 0, ∀ {τ L M P}, Measured g b a τ L P → Watch.Precision M →
      (∀ᶠ i in atTop, Allows (loss K) (M i) (L i) (clock P i)) →
      Certified b τ K P ∧ b.Ahead (phase P) M := by
  obtain ⟨K,hK,h⟩ := models p hm ha
  refine ⟨K,hK,fun {τ L M P} hr hp ht => ?_⟩
  have hb : ∀ᶠ i in atTop,
      Resolves (P i) (b.area i) (log (b.a.o.φ (b.parameter (τ i)))) (K*log (b.area i)) ∧
      |phase P i-gaussMap^[i] x| ≤ exp (-M i) := by
    filter_upwards [h,hr,hp.top.eventually (eventually_ge_atTop (log 3)),ht,
      b.area_top.eventually (test hK)] with i hi he hh hl hk
    obtain ⟨hu,hw,f,hf⟩ := he
    exact hk (hi f _ hu) hw hf hh hl
  refine ⟨hb.mono fun _ hi => hi.1,b.of_accurate hx hp ?_⟩
  exact hb.mono fun _ hi => hi.2.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

end
end Tidal.Readout
