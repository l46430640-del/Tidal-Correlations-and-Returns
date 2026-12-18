import Tidal.Assembly.Copies
import Tidal.Fan.Signals

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {δ d C σ : ℝ} {u : Flux.Base} {S E : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

namespace Assembly

/-- The exceptional comparisons and arbitrarily short windows use exactly
the same collection of rates and the same records as the ordinary ones. -/
def Detail (E : Set ℝ) (l : ℝ) (r : ℕ → ℝ) (U : Fresh.Minimum → Set ℝ)
    (a : Fan.MinimumAtMark → Fresh.Minimum) : Fresh.DataLaw E := fun q i j v t =>
  Echo.Outcomes E l i j v t ∧ Streak.Joint E r l q i j v t ∧ Fan.Spectrum E l U a q i j v t

theorem Aligned.available (h : N.Aligned w) (he : E ⊆ S) : Echo.Available δ d C σ u w E :=
  fun l hl => ⟨N.changes ⟨l,he hl⟩,fun c => ⟨_,h.complete c ⟨l,he hl⟩⟩⟩

def Comparison (N : Assembly δ d C σ u S) (E : Set ℝ) (he : E ⊆ S) :=
  ∀ r, Resolution.Scale r → ∀ᵐ l ∂volume.restrict E, ∃ hl : l ∈ E,
    (∀ᵐ m ∂volume.restrict E, PairData (Selection.record u l) (Selection.record u m)) ∧
    ∃ U, Fresh.GoodSets E (N.changes ⟨l,he hl⟩) l U ∧ ∃ a, ∀ c,
      Fresh.Signals (N.model c ⟨l,he hl⟩) (Detail E l r U a)

theorem Aligned.comparison (h : N.Aligned w) (he : E ⊆ S)
    (hs : E ⊆ Selection.selected C σ u) (hc : IsCompact E) (ht : Echo.Thick E)
    (hp : 0 < volume E) (hf : Echo.Uniform E (Selection.record u)) :
    N.Comparison E he := by
  have hm := Selection.measurable_record u
  have hd := hc.measurableSet
  intro r hr
  filter_upwards [ae_restrict_mem hd,(h.available he).outcomes hs hc ht hp,
    Streak.joint hf hd hm hr,Fresh.possible hf hd hm,Fan.choices hf hd hm,
    Streak.sharp hf hd hm] with l hl ho hj ha hb hs
  let z : S := ⟨l,he hl⟩
  obtain ⟨hm,_,hd⟩ := h.full z
  choose U hU hU₁ hU₂ hU₃ hU₄ using fun s : Fresh.Minimum => ha (N.changes z) hm hd s.val s.property
  choose a hA using fun b : Fan.MinimumAtMark => Fan.compatible hf hl b.property
  refine ⟨hl,ho.1,U,fun s => ⟨hU s,hU₁ s,hU₂ s,hU₃ s⟩,a,fun c =>
    Fresh.signals (N.model c z) _ (hf.regular.point _ (mem_image_of_mem _ hl)) ?_⟩
  exact ⟨ho.2,hj,hb,hU₄,fun b =>
    Fan.all_curves (Fan.limit hf hl hs) hb (hU₃ _) (a b).property (hA b) (hU₄ _)⟩

/-- Specialize an arbitrary signal law to the chosen records. In the west
one may take data from any member of the family, with its own choice of axes. -/
theorem Aligned.recordings (h : N.Aligned w) (he : E ⊆ S) {l : S} {c : ℝ}
    {P : Fresh.DataLaw E} (hs : Fresh.Signals (N.model c l) P)
    (x : Rider (Data.first d)) (y : Rider (Data.second d))
    (a : Axes (N.west l x)) (j : ℕ → Scan.Cut)
    (e : ∀ z : E, Axes (N.east ⟨z,he z.2⟩ y)) (k : E → ℕ → Scan.Cut) (ε : ℝ) :
    let X := a.signal ((N.model c l).world ε).g
    let Y (z : E) := (e z).signal ((N.model c l).world (z.val-l)).g
    P (fun i => ((N.west l x).continuants i).1) (Scan.word X j) (Scan.lengths X j)
      (fun z => Scan.word (Y z) (k z)) (fun z => Scan.lengths (Y z) (k z)) := by
  have hb := h.west c l x 0
  have hw := fun z : E => h.east c l ⟨z,he z.2⟩ y
  have hu := hs x.x y.x x.v y.v (N.west l x)
    (fun z => N.east ⟨z,he z.2⟩ y) hb hw a j e k
  dsimp only at hu ⊢
  rw [(hb.scan a j).1,(hb.scan a j).2] at hu
  rwa [((h.west c l x ε).scan a j).1,((h.west c l x ε).scan a j).2]

end Assembly

end
end Tidal.Letter
