import Tidal.Science.Adaptive
import Tidal.Crossover.Onset
import Tidal.Crossover.Weight

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Count t=0 at the first disagreement in the original pair.
The observer can choose both subsequences after recording the data. -/

variable {A C x y : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

def after (b : Logbook A C x) (c : Logbook A C y)
    (n : ℕ) (s t : Finset ℕ) (k : ℕ) (F : Marks k → ℝ) :=
  let g := first b c
  comparisons b c (n+g) (skip g s) (skip g t) k F

theorem after_eq (b : Logbook A C x) (c : Logbook A C y)
    (u : Trial) (hp : u.p = shifted x y (first b c)) (k : ℕ) (F : Marks k → ℝ) :
    after b c u.N u.s u.t k F = payoff u F := by
  let a := first b c
  have he : after b c u.N u.s u.t k F = payoff (padded u (x,y) a) F := by
    simp only [after,comparisons,segment_eq]
    rfl
  rw [he,payoff,meanOn,padded_labels u _ a hp]
  simp only [payoff,meanOn,Trial.starts,padded,skip_card]

theorem Law.onset (h : Law x Y D) (b : Logbook A C x) (r : ∀ ε, Logbook A C (Y ε))
    (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ, K*log (m ε) ≤ n →
      ∀ s ∈ keep η n, ∀ t ∈ keep η n, s.card = t.card →
        0 < s.card-(k-1) ∧ ∀ F : Marks k → ℝ, (∀ w, |F w| ≤ 1) →
          |after b (r ε) n s t k F - ∫ q, F (readout (Deviation.record k) q) ∂invariant| ≤ δ := by
  obtain ⟨η,hη,K,hK,hg⟩ := h.toTrack.onset k hd
  refine ⟨η,hη,K,hK,?_⟩
  filter_upwards [hg] with ε he n hn s hs t ht hh
  let u : Trial := ⟨n,shifted x (Y ε) (first b (r ε)),s,t,(kept.mp hs).1,(kept.mp ht).1,hh⟩
  obtain ⟨hl,_,hu⟩ := he u (by simp [u,first_eq]) hn (kept.mp hs).2
  refine ⟨hl,fun F hF => ?_⟩
  rw [after_eq b (r ε) u rfl k F]
  exact hu F hF

end
end Tidal.Letter
