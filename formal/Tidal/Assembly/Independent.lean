import Tidal.Assembly.Autonomous
import Tidal.Bell.Snapshot

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Cluster (budget)
open Bell (roundAt price Detector)
open Spelling (peak peak_pos)

variable {δ d C σ c b B η ε α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R w k L J : ℕ}

/-- Correct relative timing and both correct dates from a local rule.
All the quantifiers on the launches refer to the same spacetime. -/
def Punctual (N : Assembly δ d C σ u S) (P : Bell.LocalRule) (R w : ℕ) (p : ℕ → ℝ)
    (l : S) (ε : ℝ) :=
  ε ∈ N.changes l ∧ N.Splits l ε ∧
    ∀ c (r : Rider (Data.first d)) (t : Rider (Data.second d))
      (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i k,
      let X := ((N.model c l).world ε).g
      Bell.Exact (Bell.current R p P (f.signal X) (g.signal X) i k) w (N.positions l ε)

def independent (N : Assembly δ d C σ u S) (R w : ℕ) (ρ : ℝ) :=
  {c : ℝ | ∃ b P, ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > ρ,
    ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
      {ε | N.Punctual P R w (price c b) ⟨l,hl⟩ ε}ᶜ) ≤ ENNReal.ofReal (α*r)}

theorem Aligned.punctual (h : N.Aligned v) {P : Detector} {p : ℕ → ℝ}
    (hs : N.Strikes 0 1 w P p l ε) (hR : 1 < R) (round : Bool) :
    N.Punctual (Bell.only R round P) R w p l ε := by
  refine ⟨hs.1,hs.2.1,?_⟩
  intro c r t f g i j
  obtain ⟨hx,hy⟩ := h.signals hs.1 c r t f g
  exact hs.2.2.current hx hy hR round i j

theorem Aligned.use_current (h : N.Aligned v) (hR : 1 < R) {P : Detector} {ρ : ℝ}
    (hr : ρ ≤ α)
    (hJ : ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ β > ρ,
      ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
        {ε | N.Strikes 0 1 w P (price c b) ⟨l,hl⟩ ε}ᶜ) ≤ ENNReal.ofReal (β*r)) :
    c ∈ N.independent R w α := by
  refine ⟨b,Bell.only R false P,?_⟩
  filter_upwards [hJ] with l hl
  obtain ⟨he,hp⟩ := hl
  refine ⟨he,fun β hβ => ?_⟩
  filter_upwards [hp β (hr.trans_lt hβ)] with r hb
  refine (measure_mono ?_).trans hb
  exact fun _ hv => ⟨hv.1,fun hh => hv.2 (h.punctual hh hR false)⟩

theorem Aligned.independent (h : N.Aligned v) (hu : N.Autonomous)
    (hR : 1 < R) (hk : 0 < k) (hr : 6/5*peak k ≤ α) (hc : 2*((w:ℝ)+k) < c) :
    c ∈ N.independent R w α := by
  obtain ⟨J,hJ⟩ := hu w k hk c hc 0 0 1 one_pos
  exact h.use_current hR hr hJ

theorem simulate {l : S} {P : Bell.LocalRule} {Z : ℝ}
    (hp : N.Punctual P R w (price c b) l ε) (hR : 1 < R)
    (ha : 2*log (m ε) ≤ roundAt u l (N.changes l) w ε)
    (hz : price c b (roundAt u l (N.changes l) w ε) ≤ Z) :
    N.Success (Bell.simulate R (price c b) P) R w l ε Z := by
  refine ⟨hp.1,hp.2.1,?_⟩
  intro t r s f g i j
  exact (hp.2.2 t r s f g i j).simulate hR ha hz

/-- The amplitude budget buys all the current display's digits
at the required time. It can ignore earlier unavailable digits
because success of a punctual alarm entails silence then. -/
theorem independent_subset (hR : 1 < R) : N.independent R w α ⊆ N.feasible R w α := by
  rintro c ⟨b,P,hP⟩
  let z := b+2*log (1/Entropy.h)+1
  refine ⟨z,Bell.simulate R (price c b) P,?_⟩
  filter_upwards [hP] with l hl
  obtain ⟨hl,hp⟩ := hl
  let a : S := ⟨l,hl⟩
  have hh := (Bell.difference (N.model 0 a) w c b).eventually_lt_const (lt_add_one _)
  have he : ∀ᶠ ε in 𝓝[N.changes a] 0,
      N.Punctual P R w (price c b) a ε →
      N.Success (Bell.simulate R (price c b) P) R w a ε (budget c z ε) := by
    filter_upwards [(Bell.timing (N.model 0 a) w).2,hh] with ε hi hv hy
    refine simulate hy hR hi ?_
    unfold z
    simp only [budget] at hv ⊢
    linarith only [hv]
  obtain ⟨t,ht,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_nhdsWithin_iff.mp he).filter_mono nhdsWithin_le_nhds)
  refine ⟨hl,fun β hβ => ?_⟩
  filter_upwards [hp β hβ,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hb hr
  refine (measure_mono ?_).trans hb
  rintro ε ⟨hm,hf⟩
  exact ⟨hm,fun hj => hf (hg ⟨hm.1,hm.2.trans hr⟩ hj.1 hj)⟩

end
end Tidal.Letter.Assembly
