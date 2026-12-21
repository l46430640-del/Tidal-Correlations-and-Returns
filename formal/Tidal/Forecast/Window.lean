import Tidal.Forecast.Report
import Tidal.Watch.Deadline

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

/-- This cap uses one fixed logarithmic loss on each controlled family. -/
def Cap (K : ℝ) (a : Train) (J : ℕ → ℕ) (ψ : ℝ → ℝ) (M : ℕ → ℝ) :=
  ∀ᶠ k in atTop, ∃ u ∈ strip a ψ (J k),
    M k + K*log (a.o.T u) ≤ 2*a.o.T u

def Calibrates (C δ K : ℝ) : Prop :=
  ∀ {a : Train} {x : ℝ} {J : ℕ → ℕ} {γ ψ : ℝ → ℝ},
    Controlled a C → Timing.Chain a x J C → Path a.o γ δ → Path a.o ψ δ →
    ∀ {M r : ℕ → ℝ}, Watch.Precision M → Cap K a J ψ M →
    (∀ᶠ k in atTop, Report a γ (J k) (exp (-M k)) (r k)) → Watch.Accurate x M r

theorem precision (C : ℝ) (hd : 0 < δ) : ∃ K > 0, Calibrates C δ K := by
  obtain ⟨K,hK,h⟩ := accuracy C hd
  refine ⟨K+1,by positivity,?_⟩
  intro a x J γ ψ ha e hγ hψ M r hm hc hr
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm.top)
  filter_upwards [e.increasing.tendsto_atTop.eventually (h ha hγ hψ),
    hc,hr,ht.eventually_le_const (by norm_num : (0:ℝ)<1/10)] with k hk he hy hl
  obtain ⟨u,hu,hb⟩ := he
  have ho := hk (e.right k) u hu
  exact ho.correct (e.point.iter k).1 (e.rank k) hl (exp_pos _).le (cost ho.high hb) hy

theorem date (e : Timing.Chain a x J C)
    (h : ∀ᶠ k in atTop, U k ∈ strip a ψ (J k)) :
    Tendsto (fun k => a.o.T (U k)) atTop atTop :=
  a.o.T_atTop.comp (Passage.later e.increasing.tendsto_atTop (h.mono fun _ hu => holds hu))

end
end Tidal.Forecast
