import Tidal.Forecast.Window
import Tidal.Advance.Forecast
import Tidal.Tally.Segments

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

open Letter

def Comparison (x : ℝ) (D : ℕ → ℕ) (k : ℕ) (y ε : ℝ) :=
  let b := common Watch.future y ε
  let d := common digit y ε
  let l := Nat.findGreatest (fun j => j < d ∧ D (k+j) ≠ 2) d
  b ≤ d ∧ 2^(d-b-1) ≤ k+b+3 ∧ (∀ j, b < j → j < d → D (k+j) = 2) ∧
  (b = d ∨ b = l ∨ (b = l+1 ∧ IsLeast (gaussMap^[b] '' input y ε) Deviation.median)) ∧
  gaussMap^[k] x ∈ input y ε

structure Prefixes (γ : ℝ → ℝ) (w : Duration.Schedule a J) (x : ℝ) (M r : ℕ → ℝ) : Prop where
  bits : Guaranteed Watch.future (fun k j => Pulse.observed a γ w (k+(j+1))) r M
  digits : Guaranteed digit (fun k j => Tally.length γ w (k+j)) r M
  binary : Tendsto (fun k => common Watch.future (r k) (exp (-M k))/M k) atTop (𝓝 (1/h))
  counts : Tendsto (fun k => common digit (r k) (exp (-M k))/M k) atTop (𝓝 (1/h))
  delay : ∀ᶠ k in atTop, Comparison x (Tally.length γ w) k (r k) (exp (-M k))

variable (p : Cutoff.Track a γ C δ) (e : Timing.Chain a x J C) (s : Record a J γ w)
include p e s

theorem compare (g : Generic.Standard x) :
    ∀ᶠ k : ℕ in atTop, ∀ y ε, gaussMap^[k] x ∈ input y ε →
      Comparison x (Tally.length γ w) k y ε := by
  have hx := g.exists_pair.choose_spec.left
  filter_upwards [hx.deficit] with k hk y ε hy
  have hd (j : ℕ) : Tally.length γ w (k+j) = digit (gaussMap^[k] x) j := by
    rw [Tally.digit p e s,digit,digit,add_comm k,Function.iterate_add_apply]
  refine ⟨shorter y ε,hk y ε hy,fun j hj hl => (hd j).trans (twos hy hj hl),?_,hy⟩
  simpa only [Watch.last,hd] using deadlines hy

theorem forecast (g : Generic.Standard x) (hm : Watch.Precision M)
    (hr : Watch.Accurate x M r) : Prefixes γ w x M r := by
  have hx := g.exists_pair.choose_spec.left
  refine ⟨?_,?_,hx.prediction hm bit_read hr,hx.prediction hm digit_read hr,?_⟩
  · filter_upwards [hx.full hm hr bit_read] with k hk
    refine ⟨hk.1,fun z hz i hi => ?_⟩
    rw [hk.2 z hz i hi,s.word e p.full,Watch.future,add_comm k,← Function.iterate_add_apply]
  · filter_upwards [hx.full hm hr digit_read] with k hk
    refine ⟨hk.1,fun z hz i hi => ?_⟩
    rw [hk.2 z hz i hi,Tally.digit p e s,digit,digit,add_comm k,Function.iterate_add_apply]
  filter_upwards [hr,compare p e s g] with k hk h
  exact h _ _ ⟨e.point.iter k,hk.trans (by linarith only [exp_pos (-M k)])⟩

end
end Tidal.Forecast
