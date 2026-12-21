import Tidal.Forecast.Ceiling
import Tidal.Forecast.Prefixes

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

theorem path (p : Cutoff.Track a γ C δ) (hd : 0 < δ) : Transits.Path a.o γ δ := by
  have h : ∀ᶠ t in atTop, Flying a.o γ δ t := by
    filter_upwards [eventually_ge_atTop (a.z 0)] with t ht
    obtain ⟨i,hi⟩ := Pulse.cover ht
    exact (p.full i).speed t hi
  apply Transits.path hd (h.mono fun _ ht => ht.1)
  filter_upwards [h,eventually_ge_atTop a.o.a] with t hf ht
  obtain ⟨_,v,hv,he⟩ := hf
  refine ⟨_,he,?_⟩
  rw [abs_mul,abs_of_pos (a.o.rpos ht)]
  exact mul_le_of_le_one_right (a.o.rpos ht).le hv

theorem rule (p : Cutoff.Track a γ C δ) (e : Timing.Chain a x J C) (s : Record a J γ w)
    (g : Generic.Standard x) (hd : 0 < δ) (hc : Calibrates C δ K) (hψ : Transits.Path a.o ψ δ)
    (hm : Watch.Precision M) (hb : Cap K a J ψ M)
    (hr : ∀ᶠ k in atTop, Report a γ (J k) (exp (-M k)) (r k)) : Prefixes γ w x M r :=
  forecast p e s g hm (hc p.toControlled e (path p hd) hψ hm hb hr)

def sampled (a : Train) (γ : ℝ → ℝ) (T : ℕ → ℝ) (k : ℕ) :=
  Letter.Tilt.spread (S (body a γ (T k)))-1

theorem limit {N : ℕ → ℕ} (hm : Watch.Precision M)
    (hv : Tendsto (fun k => M k/atTime a U k) atTop (𝓝 2))
    (hN : Tendsto (fun k => (N k:ℝ)/M k) atTop (𝓝 (1/h))) :
    Tendsto (fun k => (N k:ℝ)/atTime a U k) atTop (𝓝 (2/h)) := by
  have hh := hN.mul hv
  rw [show 1/h*2 = 2/h by ring] at hh
  apply hh.congr'
  filter_upwards [hm.top.eventually (eventually_gt_atTop 0)] with k hk
  exact div_mul_div_cancel₀ hk.ne'

theorem exact_reading {T : ℕ → ℝ} (p : Cutoff.Track a γ C δ)
    (e : Timing.Chain a x J C) (s : Record a J γ w)
    (g : Generic.Standard x) (hd : 0 < δ) (hc : Calibrates C δ K) (hψ : Transits.Path a.o ψ δ)
    (hT : ∀ᶠ k in atTop, T k ∈ strip a γ (J k)) (hU : ∀ᶠ k in atTop, U k ∈ strip a ψ (J k)) :
    let M := budget K a U
    let r := sampled a γ T
    Prefixes γ w x M r ∧
    Tendsto (fun k => common Watch.future (r k) (exp (-M k))/atTime a U k) atTop (𝓝 (2/h)) ∧
    Tendsto (fun k => common digit (r k) (exp (-M k))/atTime a U k) atTop (𝓝 (2/h)) := by
  intro M r
  obtain ⟨hm,hv⟩ := sharp e hU K
  have hr : ∀ᶠ k in atTop, Report a γ (J k) (exp (-M k)) (r k) := by
    filter_upwards [hT] with k hk
    exact ⟨_,hk,.inr (.inr (.inr (by
                                 simp only [r,sampled,sub_self,abs_zero]
                                 exact (exp_pos _).le)))⟩
  have q := rule p e s g hd hc hψ hm (fits hU K) hr
  exact ⟨q,limit hm hv q.binary,limit hm hv q.counts⟩

end
end Tidal.Forecast
