import Tidal.Forecast.Sites
import Tidal.Tally.Common

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Forecast
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Particle
open Transits Spectral
open scoped Classical
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {x C A B K δ t u ε y m : ℝ}
    {i k : ℕ} {J : ℕ → ℕ}

open BianchiIX Entropy Watch
variable {r M U : ℕ → ℝ} {w : Duration.Schedule a J}

open Generic

def Reads (a : Train) (J : ℕ → ℕ) (γ : ℝ → ℝ)
    (w : Duration.Schedule a J) (x δ K : ℝ) : Prop :=
  ∀ ψ, Transits.Path a.o ψ δ → ∀ M r, Watch.Precision M → Cap K a J ψ M →
    (∀ᶠ k in atTop, Report a γ (J k) (exp (-M k)) (r k)) → Prefixes γ w x M r

/-- The reference clock, sensor, noise and desired precision can all be
chosen after selecting one restart and the observational calendars. -/
theorem common_rule (C : ℝ) (hd : 0 < δ) :
    ∃ K > 0, ∀ {o : Orbit}, Survey o C → ∀ L : ℝ,
    ∃ d ≥ L, ∃ a : Train, ∃ x J, Later o a.o d ∧ L ≤ a.T 0 ∧
      Standard x ∧ Timing.Chain a x J C ∧ ∀ γ, travelling a.o γ → 2*δ ≤ |sin (γ 0)| →
        ∃ w : Duration.Schedule a J, Cutoff.Track a γ C δ ∧ Record a J γ w ∧
          Tally.length γ w = Entropy.digit x ∧ Tally.Calendar x γ w ∧ Reads a J γ w x δ K := by
  obtain ⟨K,hK,hc⟩ := precision C hd
  refine ⟨K,hK,fun {o} h L => ?_⟩
  obtain ⟨d,hl,a,x,J,ho,ht,g,e,hγ⟩ := Tally.common h hd L
  refine ⟨d,hl,a,x,J,ho,ht,g,e,fun γ hv hh => ?_⟩
  obtain ⟨w,p,s,hw,hf⟩ := hγ γ hv hh
  exact ⟨w,p,s,hw,hf,fun _ hψ _ _ => rule p e s g hd hc hψ⟩

end
end Tidal.Forecast
