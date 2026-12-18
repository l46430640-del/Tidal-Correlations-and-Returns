import Tidal.Science.Layer

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Timing Boundary
variable {x y A C τ g δ : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

/-- The reference index can be the first difference seen by the two
observers. The same cutoff inequalities apply to both kinds of clock. -/
structure Edge (b : Logbook A C x) (c : Logbook A C y) (τ L : ℝ)
    (r : Instrument) (δ m W K : ℝ) : Prop where
  early : sL L ≤ m - K*log m → ∀ i < paired b c τ L r, b.word i = c.word i
  critical : |sL L-m| ≤ W*log m →
    |(b.visible τ L r:ℝ)-first b c| ≤ K*log m ∧
    |(c.visible τ L r:ℝ)-first b c| ≤ K*log m ∧
    mistakes b c (paired b c τ L r) ≤ K*log m
  late : m + K*log m ≤ sL L →
    let n := paired b c τ L r
    first b c < n ∧ |mistakes b c n/((n:ℝ)-first b c)-1/2| ≤ δ

theorem Law.edge (p : Law x Y D) (A C : ℝ) (hg : 0 < g) (hτ : 0 < τ) (r : Instrument)
    (hδ : 0 < δ) (W : ℝ) :
    ∃ K > 0, ∃ L₀ : ℝ, ∀ᶠ ε in 𝓝[D] 0,
      ∀ (b : Logbook A C x) (c : Logbook A C (Y ε)),
        (r = .proper → b.start.G ≤ g ∧ c.start.G ≤ g) →
      ∀ L ≥ L₀, Edge b c τ L r δ (m ε) W K := by
  obtain ⟨B,hB,M,hM,L₀,he⟩ := p.layer A C hg hτ r
  obtain ⟨F,hF,hf⟩ := fresh p.toTrack hδ
  obtain ⟨_,_,hi⟩ := p.locate
  have hp := half_pos (log_pos one_lt_two)
  let K := max ((W+B)/(log 2/2)) (M*F+B)
  have hK : 0 < K := lt_max_of_lt_right (by positivity)
  refine ⟨K,hK,L₀,?_⟩
  filter_upwards [he,hf,hi,p.base.logs.filter_mono (nhdsWithin_mono 0 p.positive)]
    with ε he hf hi hm b c h L hl
  have hx := he x (by simp) b (fun e => (h e).1) L hl
  have hy := he (Y ε) (by simp) c (fun e => (h e).2) L hl
  have hn := hx.paired hy
  have h₀ : 0 < log (m ε) := one_pos.trans_le hm.1
  have hk : M*F+B ≤ K := le_max_right _ _
  have hk' : (W+B)/(log 2/2) ≤ K := le_max_left _ _
  have hu := mul_le_mul_of_nonneg_right hk h₀.le
  have hq := mul_le_mul_of_nonneg_right hk' h₀.le
  have hv := mul_nonneg (mul_pos hM hF).le h₀.le
  constructor
  · intro hs i hi'
    have ht := hn.intact (by linarith only [hs,hu,hv])
    rw [b.word_eq,c.word_eq]
    exact not_ne_iff.mp (hi.2.2 i (hi'.trans_le ht))
  · intro hs
    rw [first_eq b c,mistakes_eq]
    have hr : (|sL L-m ε|+B*log (m ε))/(log 2/2) ≤ K*log (m ε) := by
      rw [div_mul_eq_mul_div] at hq
      exact (div_le_div_of_nonneg_right (by linarith only [hs]) hp.le).trans hq
    refine ⟨hx.locate.trans hr,hy.locate.trans hr,?_⟩
    exact (paid hi.2 _).2.trans (max_le ((le_abs_self _).trans (hn.locate.trans hr))
      (mul_pos hK h₀).le)
  intro hs
  dsimp only
  rw [first_eq b c,mistakes_eq]
  have hv' := hn.new hM h₀ hF (by linarith only [hs,hu])
  exact ⟨Nat.cast_lt.mp (sub_pos.mp ((mul_pos hF h₀).trans_le hv')),hf _ hv'⟩

end
end Tidal.Letter
