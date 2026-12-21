import Tidal.Latitude.Alternating
import Tidal.Passage.Summit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

variable {r : ℕ → ℝ} {P : ℕ → Prop} {E : Set ℝ}

/-- On every late sweep, enumerate the chosen physical events by
a strictly interior representative whenever the predicate holds. -/
structure Lists (a : Train) (r : ℕ → ℝ) (P : ℕ → Prop) (E : Set ℝ) : Prop where
  inside : ∀ i, r i ∈ arc a i
  enumerates : ∀ᶠ i in atTop, (P i → r i < crest a i) ∧
    ∀ t ∈ arc a i, t ∈ E ↔ P i ∧ t = r i

theorem filter_count (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.filter P (Finset.range n)).card:ℝ) = Polarity.all P n := by
  rw [Polarity.all,← Finset.sum_boole P (Finset.range n)]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

namespace Lists
variable (h : Lists a r P E)
include h

theorem monotone : Monotone r :=
  monotone_nat_of_le_succ fun i => arc_order (Nat.lt_succ_self i) (h.inside i) (h.inside _)

theorem diverges : Tendsto r atTop atTop :=
  Passage.later tendsto_id (.of_forall h.inside)

theorem late (t₀ : ℝ) : ∀ᶠ i in atTop, (r i ∈ E ∧ t₀ ≤ r i) ↔ P i := by
  filter_upwards [h.enumerates,h.diverges.eventually (eventually_ge_atTop t₀)] with i hi ht
  simp only [hi.2 _ (h.inside i),and_true,ht]

theorem enumeration : ∀ᶠ t₀ in atTop, ∀ t : ℝ,
    ((E ∩ Ico t₀ t).ncard:ℝ) =
      Polarity.all (fun i => r i ∈ E ∧ t₀ ≤ r i) (Timing.index r t) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h.enumerates
  filter_upwards [eventually_gt_atTop (a.z k),eventually_ge_atTop (a.z 0)]
    with t₀ ht₀ hz t
  let F := (Finset.range (Timing.index r t)).filter fun i => r i ∈ E ∧ t₀ ≤ r i
  have hh (i : ℕ) : i ∈ F ↔ r i < t ∧ r i ∈ E ∧ t₀ ≤ r i := by
    rw [Finset.mem_filter,Finset.mem_range,Timing.index_iff h.monotone h.diverges]
  have hl (x : ℝ) (hx : t₀ ≤ x) (i : ℕ) (hi : x ∈ arc a i) :
      (P i → r i < crest a i) ∧ ∀ t ∈ arc a i, t ∈ E ↔ P i ∧ t = r i := by
    exact hk i (Nat.le_of_lt_succ ((zeroes a).lt_iff_lt.mp
      ((ht₀.trans_le hx).trans_le (arc_slot hi).2)))
  have hm (i j : ℕ) (hi : i ∈ F) (hij : i < j) : r i < r j := by
    obtain ⟨_,hE,hta⟩ := (hh i).mp hi
    have hb := hl _ hta i (h.inside i)
    exact (hb.1 ((hb.2 _ (h.inside i)).mp hE).1).trans_le
      (arc_order hij (right_mem_Icc.mpr ((h.inside i).1.trans (h.inside i).2)) (h.inside _))
  have he : E ∩ Ico t₀ t = r '' (↑F : Set ℕ) := by
    ext y
    constructor
    · rintro ⟨hy,hy₁,hy₂⟩
      obtain ⟨i,hi⟩ := cover (hz.trans hy₁)
      have hv := (((hl y hy₁ i hi).2 y hi).mp hy).2
      subst y
      exact ⟨i,(hh i).mpr ⟨hy₂,hy,hy₁⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨h1,h2,h3⟩ := (hh i).mp hi
    exact ⟨h2,h3,h1⟩
  have hin : InjOn r (↑F : Set ℕ) := by
    intro i hi j hj e
    exact le_antisymm (le_of_not_gt fun h' => (hm j i hj h').ne e.symm)
      (le_of_not_gt fun h' => (hm i j hi h').ne e)
  rw [he,hin.ncard_image,Set.ncard_coe_finset]
  exact filter_count _ _

end Lists

end
end Tidal.Latitude
