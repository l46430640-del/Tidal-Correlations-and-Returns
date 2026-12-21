import Tidal.Forecast.Decision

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

variable (p : Cutoff.Track a γ C δ) (e : Timing.Chain a x J C)
  (s : Record a J γ w) (hd : 0 < δ)
include p e s hd

theorem sites :
    ∀ᶠ k in atTop, strip a γ (J k) = Icc (w.hit (J k)) (w.bit k) ∧
      Pass a (J k) γ (w.hit (J k)) ∧ w.hit (J k) < w.bit k := by
  filter_upwards [e.increasing.tendsto_atTop.eventually (spans (path p hd) p.toControlled)]
    with k hi
  obtain ⟨hl,hf⟩ := s.hits _ _ hi.negative
  have hu := hi.unique (b := true) (hi.positive (e.right k)) (s.bit k)
  exact ⟨by rw [Transits.strip,hf,hu],s.hit _ hl,((s.chronology e p.full).2.2 k).1⟩

theorem measure_height {b : ℕ → Bool} {z : ℕ → ℝ}
    (hz : ∀ᶠ k in atTop,
      let H := if b k then (S (body a γ (w.bit k))).re
        else -(S (body a γ (w.hit (J k)))).re
      |z k-H| ≤ exp (-M k)*H) :
    ∀ᶠ k in atTop, Report a γ (J k) (exp (-M k))
      (if b k then Tube.phaseE (z k) else Tube.phaseP (z k)) := by
  filter_upwards [sites p e s hd,hz] with k hs hk
  rcases hs with ⟨he,hp,hl⟩
  cases hb : b k <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hk ⊢
  · exact ⟨_,he.symm ▸ left_mem_Icc.mpr hl.le,.inl ⟨hp.2,_,hk,rfl⟩⟩
  exact ⟨_,he.symm ▸ right_mem_Icc.mpr hl.le,.inr (.inl ⟨(s.bit k).2,_,hk,rfl⟩)⟩

end
end Tidal.Forecast
