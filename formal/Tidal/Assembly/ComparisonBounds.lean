import Tidal.Assembly.Bands
import Tidal.Assembly.Unscheduled

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open scoped ENNReal
open Spelling (peak peak_pos)

variable {δ d C σ c b B η ε α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R w k L J : ℕ}

def localCost (N : Assembly δ d C σ u S) (R w : ℕ) (α : ℝ) :=
  sInf (N.independent R w α)

def localError (N : Assembly δ d C σ u S) (R w : ℕ) (c : ℝ) :=
  sInf {α : ℝ | 0 < α ∧ c ∈ N.independent R w α}

def blindCost (N : Assembly δ d C σ u S) (R w : ℕ) (α : ℝ) :=
  sInf (N.blind R w α)

def blindError (N : Assembly δ d C σ u S) (R w : ℕ) (c : ℝ) :=
  sInf {α : ℝ | 0 < α ∧ c ∈ N.blind R w α}

/-- In order: full history with amplitude, then the current pair
without amplitude, then the added requirement of punctuality. -/
def ComparisonBounds (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ w : ℕ,
    (∀ α ∈ Ioo (0:ℝ) (1/2), ∀ k : ℕ, 6/5*peak k ≤ α →
      (N.independent R w α).Nonempty ∧
        N.cost R w α ≤ N.blindCost R w α ∧ N.blindCost R w α ≤ N.localCost R w α ∧
        N.localCost R w α ≤ 2*((w:ℝ)+k)) ∧
    ∀ k : ℕ, 0 < k → ∀ c ∈ Ioc (2*((w:ℝ)+k)) (2*((w:ℝ)+k+1)),
      N.errorFloor R w c ≤ N.blindError R w c ∧ N.blindError R w c ≤ N.localError R w c ∧
      N.localError R w c ≤ 6/5*peak k

theorem Aligned.comparisonBounds (h : N.Aligned v) (hu : N.Autonomous)
    (hr : N.Replay) (hd : N.Obstruction) (hp : 0 < volume S) : N.ComparisonBounds := by
  intro R hR w
  constructor
  · intro α hα k hk
    have hk' : 0 < k := by
      by_contra! hv
      rw [Nat.eq_zero_of_le_zero hv,Spelling.empty] at hk
      linarith only [hk,hα.2]
    have hc : (N.independent R w α).Nonempty :=
      ⟨_,h.independent hu hR hk' hk (lt_add_one (2*((w:ℝ)+k)))⟩
    have hb : ∀ c ∈ N.feasible R w α, 2*((w:ℝ)+1) ≤ c :=
      fun _ he => (h.strict hd hp hR hα he).le
    have hb' : BddBelow (N.feasible R w α) := ⟨_,hb⟩
    have hi := hr.subset (w := w) (α := α) hR
    refine ⟨hc,csInf_le_csInf hb' (hc.mono to_blind) hi,
      csInf_le_csInf (hb'.mono hi) hc to_blind,?_⟩
    by_contra! he
    obtain ⟨c,hc,hc'⟩ := exists_between he
    exact hc'.not_ge (csInf_le ⟨_,fun _ hv => hb _ (independent_subset hR hv)⟩
      (h.independent hu hR hk' hk hc))
  intro k hk c hc
  let H (F : ℝ → Set ℝ) := {α : ℝ | 0 < α ∧ c ∈ F α}
  have hi : 6/5*peak k ∈ H (N.independent R w) :=
    ⟨mul_pos (by norm_num) (peak_pos k),h.independent hu hR hk le_rfl hc.1⟩
  have hb (F) : BddBelow (H F) := ⟨0,fun _ hh => hh.1.le⟩
  have hu : H (N.independent R w) ⊆ H (N.blind R w) := fun _ hh => ⟨hh.1,to_blind hh.2⟩
  have hv : H (N.blind R w) ⊆ H (N.feasible R w) := fun _ hh => ⟨hh.1,hr.subset hR hh.2⟩
  exact ⟨csInf_le_csInf (hb _) ⟨_,hu hi⟩ hv,csInf_le_csInf (hb _) ⟨_,hi⟩ hu,
    csInf_le (hb _) hi⟩

theorem ComparisonBounds.uniform (h : N.ComparisonBounds) (hs : N.Slope) (hR : 1 < R)
    (hα : α ∈ Ioo (0:ℝ) (1/2)) :
    N.blindCost R w α-2*w-2*(log (1/α)/Spelling.rate) ∈ Icc (-1.51:ℝ) 2.7 ∧
      N.localCost R w α-2*w-2*(log (1/α)/Spelling.rate) ∈ Icc (-1.51:ℝ) 2.7 := by
  obtain ⟨k,hk,hu⟩ := sufficient_count hα
  obtain ⟨ha,hm,hb⟩ := ((h R hR w).1 _ hα k hk).2
  have hv := (max_le_iff.mp (hs.uniform (w := w) hR hα).1).2
  constructor <;> constructor <;> linarith only [ha,hm,hb,hv,hu]

theorem ComparisonBounds.percent (h : N.ComparisonBounds) (hs : N.Slope) (hR : 1 < R) (w : ℕ) :
    N.blindCost R w (1/100) ∈ Icc (2*w+10:ℝ) (2*w+12) ∧
      N.localCost R w (1/100) ∈ Icc (2*w+10:ℝ) (2*w+12) := by
  obtain ⟨ha,hm,hb⟩ := ((h R hR w).1 _ (by constructor <;> norm_num) 6 sixth.le).2
  norm_num at hb
  constructor <;> constructor <;> linarith only [(hs.percent hR w).1,ha,hm,hb]

theorem ComparisonBounds.measured (h : N.ComparisonBounds) (hs : N.Bands)
    {b : ℕ → Bool} (hb : FromBits b) (hR : 1 < R) (hk : 0 < k)
    (hc : c ∈ Ioc (2*((w:ℝ)+k)) (2*((w:ℝ)+k+1))) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample b k) atTop (𝓝 F) ∧
      2/5*F ≤ N.errorFloor R w c ∧ N.errorFloor R w c ≤ N.blindError R w c ∧
        N.blindError R w c ≤ N.localError R w c ∧ N.localError R w c ≤ 11/10*F := by
  obtain ⟨ha,hm,hu⟩ := (h R hR w).2 k hk _ hc
  have hf := Spelling.density hk
  refine ⟨_,Spelling.stationary_pos k,hb.1.1 k,?_,ha,hm,?_⟩
  · linarith only [hf.2,(hs R hR w k hk _ hc).1,Spelling.peak_pos k]
  linarith only [hu,hf.1,Spelling.peak_pos k]

/-- The measurements may come from different launches in every
round. Both rounding choices on either arm obey the same decision. -/
theorem Strikes.images {a : ℕ} {P : Bell.Detector} {Z : ℕ → ℝ}
    (hs : N.Strikes B η w P Z l ε) (hR : 1 < R) (i j : Bool)
    (ha : a+w ≤ min (N.positions l ε).1 (N.positions l ε).2)
    {X Y : ℝ} (ht : (N.model c l).Images η B ε a X Y) :
    P a (Grid.read R (Z a) i X) (Grid.read R (Z a) j Y) =
      if a+w = min (N.positions l ε).1 (N.positions l ε).2 then some (N.positions l ε)
      else none := by
  have hv := ht.values (.inr hs.1)
  exact hs.2.2.2 a ha _ _ (Grid.rounded hR hv.1 le_rfl i) (Grid.rounded hR hv.2 le_rfl j)

end
end Tidal.Letter.Assembly
