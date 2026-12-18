import Tidal.Percentile.Measured

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory Letter
open scoped Classical ENNReal

open Letter.Scan

structure Result (w r : ℝ) (I : Finset ℕ) (A B : ℕ → ℝ) : Prop where
  ranks : Fits w r I (position I A) (position I B)
  median : |overlap I A B (1/2) (1/2)-(1-w)| ≤ r
  optimal : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |overlap I A B s t| ≤ 1-w+r

/-- For the calibrated law, the two observers can each change marker at
every era. The uncalibrated law only sorts one kind of marker per side. -/
structure Signal (w r : ℝ) (I : Finset ℕ) (σ τ : ℝ → ℂ) : Prop where
  calibrated : ∀ c e, Fits w r I (score σ c) (score τ e)
  sorted : ∀ c e, Result w r I (height σ c) (height τ e)

variable {w r : ℝ} {I : Finset ℕ} {A B : ℕ → ℝ}

theorem relabel (I : Finset ℕ) (A : ℕ → ℝ) {f : ℝ → ℝ} (hf : StrictMono f) :
    position I (f ∘ A) = position I A := by
  funext i
  simp only [position,Function.comp_apply,hf.le_iff_le]

theorem Result.relabel (h : Result w r I A B) {f g : ℝ → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) : Result w r I (f ∘ A) (g ∘ B) := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [overlap,Percentile.relabel I A hf,Percentile.relabel I B hg]
  · exact h.ranks
  · exact h.median
  exact h.optimal

theorem signal {A C x y ε ρ : ℝ} {b : Logbook A C x} {z : Logbook A C y}
    {g : Weaver.Metric} {f : Axes b} {a : Axes z}
    (h₁ : Readings g f) (h₂ : Readings g a)
    {k n L : ℕ} (hk : Fine k r) (hr : 0 < r) (hs : r < 1) (ht : 108*r ≤ ρ)
    (he : 0 ≤ horizon ε) (hn : 0 < n) (hb : (k:ℝ)+L ≤ r*n) (hI : I ∈ keep r n)
    (h : Fits (weight ε n) (3*r) (Finset.range (n-(k-1))) (series k x) (series k y))
    (hl : ∀ c, Close r L x (score (f.signal g) c))
    (hu : ∀ c, Close r L y (score (a.signal g) c)) :
    Signal (weight ε n) ρ I (f.signal g) (a.signal g) := by
  have hh (c e) := removed (windows hk hr he b.chain.point z.chain.point hn hb h (hl c) (hu e))
    hs he hn hI
  refine ⟨fun c e => (hh c e).2.mono (by linarith),fun c e => ?_⟩
  obtain ⟨hi,hf⟩ := hh (fun _ => c) (fun _ => e)
  have hw := weight_unit he n
  have hp := hf.positions hw (by positivity) hi (score_unit h₁ _) (score_unit h₂ _)
    (order h₁ c) (order h₂ e)
  obtain ⟨hm,ho⟩ := best hp hw
  exact ⟨hp.mono (by linarith),hm.trans (by linarith),
    fun s hu t hv => (ho s hu t hv).trans (by linarith)⟩

end
end Tidal.Percentile
