import Tidal.Assembly.Independent
import Tidal.Bell.Late
import Tidal.Watch.Uniform

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Cluster (budget)
open Bell (price)

variable {δ d C σ c b B η ε α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R w k L J : ℕ}

/-- No amplitude, no previous scalar displays and no restriction
on how early the first answer may come. -/
def Unscheduled (N : Assembly δ d C σ u S) (P : Bell.LocalRule) (R w : ℕ) (p : ℕ → ℝ)
    (l : S) (ε : ℝ) :=
  ε ∈ N.changes l ∧ N.Splits l ε ∧
    ∀ c (r : Rider (Data.first d)) (t : Rider (Data.second d))
      (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i k,
      let X := ((N.model c l).world ε).g
      Online.Timely (Bell.current R p P (f.signal X) (g.signal X) i k) w (N.positions l ε)

def blind (N : Assembly δ d C σ u S) (R w : ℕ) (ρ : ℝ) :=
  {c : ℝ | ∃ b P, ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > ρ,
    ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
      {ε | N.Unscheduled P R w (price c b) ⟨l,hl⟩ ε}ᶜ) ≤ ENNReal.ofReal (α*r)}

theorem Punctual.unscheduled {P : Bell.LocalRule} {p : ℕ → ℝ} (h : N.Punctual P R w p l ε) :
    N.Unscheduled P R w p l ε := by
  refine ⟨h.1,h.2.1,?_⟩
  intro c r t f g i j
  have hh := h.2.2 c r t f g i j
  exact ⟨_,hh.1.le,hh.2⟩

theorem to_blind : N.independent R w α ⊆ N.blind R w α := by
  rintro c ⟨b,P,hP⟩
  refine ⟨b,P,?_⟩
  filter_upwards [hP] with l hl
  obtain ⟨he,hp⟩ := hl
  refine ⟨he,fun β hβ => ?_⟩
  filter_upwards [hp β hβ] with r hb
  refine (measure_mono ?_).trans hb
  exact fun _ hv => ⟨hv.1,fun hh => hv.2 (Punctual.unscheduled hh)⟩

def Simulates (N : Assembly δ d C σ u S) (P : Bell.LocalRule) (R w : ℕ) (p : ℕ → ℝ)
    (l : S) (ε Z : ℝ) :=
  ∀ z (r : Rider (Data.first d)) (t : Rider (Data.second d))
    (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i j,
    let X := ((N.model z l).world ε).g
    Online.Timely (Bell.current R p P (f.signal X) (g.signal X) i j) w (N.positions l ε) →
      Online.Timely (Online.run (Bell.simulate R p P) R ε Z (f.signal X) (g.signal X) i j)
        w (N.positions l ε)

theorem Simulates.success {P : Bell.LocalRule} {p : ℕ → ℝ} {Z : ℝ}
    (h : N.Simulates P R w p l ε Z) (ht : N.Unscheduled P R w p l ε) :
    N.Success (Bell.simulate R p P) R w l ε Z :=
  ⟨ht.1,ht.2.1,fun z r t f g i j => h z r t f g i j (ht.2.2 z r t f g i j)⟩

/-- On the same set of bases every local strategy can be simulated
on every sufficiently small successful trial. -/
def Replay (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ (p : ℕ → ℝ) (c b : ℝ), (∀ᶠ n in atTop, p n ≤ price c b n) →
      ∀ w P, ∀ᶠ ε in 𝓝[N.changes a] 0,
        N.Simulates P R w p a ε (budget c (b+2*log (1/Entropy.h)+1) ε)

theorem Aligned.replay (h : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Replay := by
  intro R hR
  filter_upwards [ae_restrict_mem hm,(Watch.restrict hf.fiber hs hm).pull
    (Bell.freeze hR (u 0) C hd)] with l hl hx
  refine ⟨hl,?_⟩
  intro a p c b hp w P
  obtain ⟨_,hz⟩ := hx p (by
    filter_upwards [hp,Bell.price_le c b] with n hh ht using hh.trans ht)
  filter_upwards [hz.late (N.model 0 a) P,Bell.buys (N.model 0 a) w hp,self_mem_nhdsWithin]
    with ε he hu ht
  intro z r t f g i j _ hq
  obtain ⟨s,hw,hq,hq'⟩ := hq
  have hpair := h.pairing z a r t
  obtain ⟨h₁,h₂⟩ := h.signals ht z r t f g
  have h₃ := he _ _ _ _ (Bell.tracked (hpair.here_all ε f) i h₁)
    (Bell.tracked (hpair.there_all ε (.inr ht) g) j h₂) s hq hq'
  exact Bell.simulate_first hw hq hq' hR h₃ (hu _ h₃ (Nat.le_sub_of_add_le hw))

theorem Replay.subset (h : N.Replay) (hR : 1 < R) : N.blind R w α ⊆ N.feasible R w α := by
  rintro c ⟨b,P,hP⟩
  refine ⟨b+2*log (1/Entropy.h)+1,Bell.simulate R (price c b) P,?_⟩
  filter_upwards [hP,h R hR] with l hl hn
  obtain ⟨hl,hp⟩ := hl
  obtain ⟨_,hh⟩ := hn
  have he := hh (price c b) c b (.of_forall fun _ => le_rfl) w P
  obtain ⟨t,ht,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_nhdsWithin_iff.mp he).filter_mono nhdsWithin_le_nhds)
  refine ⟨hl,fun β hβ => ?_⟩
  filter_upwards [hp β hβ,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hb hr
  refine (measure_mono ?_).trans hb
  rintro ε ⟨hm,hf⟩
  exact ⟨hm,fun hj => hf ((hg ⟨hm.1,hm.2.trans hr⟩ hj.1).success hj)⟩

end
end Tidal.Letter.Assembly
