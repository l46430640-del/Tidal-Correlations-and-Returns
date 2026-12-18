import Tidal.Science.Threshold

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Passage counts at a common curvature, without aligning the
records or discarding the initial partial sweep. -/

open Timing

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}

structure Divergence (b : Logbook A C x) (c : Logbook A C y) (τ : ℝ) : Prop where
  minimum : Tendsto (fun L => min (b.raw τ L) (c.raw τ L)/Trim.scale (sL L))
    atTop (𝓝 Trim.strength)
  positive : ∀ᶠ L in atTop, 0 < b.raw τ L ∧ 0 < c.raw τ L
  high : ∀ R : ℝ, ∃ᶠ L in atTop, R < b.raw τ L/c.raw τ L
  low : ∀ r : ℝ, 0 < r → ∃ᶠ L in atTop, 0 < b.raw τ L/c.raw τ L ∧ b.raw τ L/c.raw τ L < r
  left : ∀ R : ℝ, ∃ᶠ L in atTop, ∃ i < b.complete τ L .curvature, R*c.raw τ L < b.length i
  right : ∀ R : ℝ, ∃ᶠ L in atTop, ∃ i < c.complete τ L .curvature, R*b.raw τ L < c.length i

theorem Law.counts (p : Law x Y D) (hε : ε ∈ D) (hτ : 0 < τ)
    (b : Logbook A C x) (c : Logbook A C (Y ε)) : Divergence b c τ := by
  obtain ⟨S,hr,hx,hy⟩ := p.control
  obtain ⟨M,hm,hc⟩ := hr.increment
  have hk := error_pos (Cutoff.coefficient_pos C) A C M τ
  obtain ⟨h,hl,hr'⟩ := (b.curvature τ).compared (c.curvature τ) b.chain c.chain hr hx
    (hy _ hε) hk.le (b.curvature_close τ hm (hc _ hx)) (c.curvature_close τ hm (hc _ (hy _ hε)))
    (p.perturbed ε hε).lengths
  refine ⟨h.minimum.congr' ?_,?_,fun R => ?_,fun r hu => ?_,fun R => ?_,fun R => ?_⟩
  · filter_upwards [levels] with L hL
    rw [b.raw_eq τ hL.2,c.raw_eq τ hL.2]
  · filter_upwards [levels,h.positive] with L hL ha
    rwa [b.raw_eq τ hL.2,c.raw_eq τ hL.2]
  · apply ((h.high R).and_eventually levels).mono
    rintro L ⟨ha,hL⟩
    rwa [b.raw_eq τ hL.2,c.raw_eq τ hL.2]
  · apply ((h.low r hu).and_eventually levels).mono
    rintro L ⟨ha,hL⟩
    rwa [b.raw_eq τ hL.2,c.raw_eq τ hL.2]
  · apply ((hl R).and_eventually levels).mono
    rintro L ⟨ha,hL⟩
    rw [Logbook.complete,b.visible_eq _ hτ hL.1 hL.2,c.raw_eq τ hL.2,b.digits]
    exact ha
  apply ((hr' R).and_eventually levels).mono
  rintro L ⟨ha,hL⟩
  rw [Logbook.complete,c.visible_eq _ hτ hL.1 hL.2,b.raw_eq τ hL.2,c.digits]
  exact ha

def passages (b : Logbook A C x) (K : ℝ) : ℝ :=
  (Cutoff.passages b.a b.θ K).ncard

theorem frozen (b : Logbook A C x) (c : Logbook A C y) (h : b.a = c.a)
    {K : ℝ} (hK : 0 < K) : |passages b K - passages c K| ≤ 2 := by
  cases b
  cases c
  simp only at h
  cases h
  exact Cutoff.two (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) hK

end
end Tidal.Letter
