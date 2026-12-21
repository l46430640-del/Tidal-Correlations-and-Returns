import Tidal.Strip.Across

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {s : Scale α} {a b : α → ℝ}

theorem glue_regular_at {U V : Set ℝ} (hU : IsClosed U) (hV : IsClosed V)
    {t : ℝ} {x : X} {u : ℝ → X → ℂ} (ht : t ∈ U ∪ V)
    (hu : t ∈ U → RegularAt U R t x u) (hv : t ∈ V → RegularAt V R t x u) :
    RegularAt (U ∪ V) R t x u := by
  have hc {W : Set ℝ} (hW : IsClosed W) (hw : t ∈ W → RegularAt W R t x u) :
      ContinuousWithinAt (Function.uncurry u) (W ×ˢ univ) (t,x) := by
    by_cases h : t ∈ W
    · exact (hw h).joint
    · apply continuousWithinAt_of_notMem_closure
      rw [(hW.prod isClosed_univ).closure_eq]
      exact fun hm => h hm.1
  have hj := (hc hU hu).union (hc hV hv)
  rw [← union_prod] at hj
  rcases ht with h | h
  · exact ⟨hj,(hu h).diff,(hu h).real⟩
  · exact ⟨hj,(hv h).diff,(hv h).real⟩

theorem edge_time {U : Set ℝ} (hU : IsClosed U) {t : ℝ} {u : ℝ → ℂ} {v : ℂ}
    (hu : t ∈ U → HasDerivWithinAt u v U t) : HasDerivWithinAt u v U t := by
  by_cases ht : t ∈ U
  · exact hu ht
  · have hb := notMem_closure_iff_nhdsWithin_eq_bot.mp (show t ∉ closure U by
      rwa [hU.closure_eq])
    rw [hasDerivWithinAt_iff_tendsto_slope' ht,hb]
    exact tendsto_bot

structure Cut (s : Scale α) (a b : α → ℝ) : Prop where
  first : Late s a
  last : Late s b
  order : ∀ᶠ i in s.l, a i ≤ b i

namespace Cut
variable (q : Cut s a b)

abbrev full := Band.ray q.first
abbrev left := Band.finite q.first q.order
abbrev right := Band.ray q.last

section
omit [NormedSpace ℂ X]

theorem union (q : Cut s a b) : ∀ᶠ i in s.l,
    q.full.times i = q.left.times i ∪ q.right.times i := by
  filter_upwards [q.order] with i hi
  ext t
  change a i ≤ t ↔ a i ≤ t ∧ t ≤ b i ∨ b i ≤ t
  constructor
  · intro ht
    exact (le_total t (b i)).imp_left fun h => ⟨ht,h⟩
  · exact Or.rec And.left (le_trans hi)

theorem both {Q : (α × ℝ) × X → Prop}
    (hl : ∀ᶠ z in (q.left.space X).l, Q z) (hr : ∀ᶠ z in (q.right.space X).l, Q z) :
    ∀ᶠ z in (q.full.space X).l, Q z := by
  apply slices.mpr
  filter_upwards [(slices (B := q.left)).mp hl,(slices (B := q.right)).mp hr,Scale.lift X q.union] with z h₁ h₂ he t ht
  rw [he] at ht
  exact ht.elim (h₁ t) (h₂ t)

theorem time (hl : Time q.left f g) (hr : Time q.right f g) : Time q.full f g := by
  apply slices.mpr
  filter_upwards [(slices (B := q.left)).mp hl,(slices (B := q.right)).mp hr,Scale.lift X q.union] with z h₁ h₂ he t ht
  change HasDerivWithinAt (fun r => f (z.1,r) z.2) (g (z.1,t) z.2) (q.full.times z.1) t
  rw [he]
  apply HasDerivWithinAt.union
  · exact edge_time isClosed_Icc (h₁ t)
  · exact edge_time isClosed_Ici (h₂ t)

end

theorem regular (hl : Regular q.left R f) (hr : Regular q.right R f) : Regular q.full R f := by
  apply slices.mpr
  filter_upwards [(slices (B := q.left)).mp hl,(slices (B := q.right)).mp hr,Scale.lift X q.union] with z h₁ h₂ he t ht
  change RegularAt (q.full.times z.1) R t z.2 (fun r => f (z.1,r))
  rw [he] at ht ⊢
  exact glue_regular_at isClosed_Icc isClosed_Ici ht (h₁ t) (h₂ t)

end Cut

end
end Tidal.Strip
