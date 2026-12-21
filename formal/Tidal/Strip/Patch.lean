import Tidal.Strip.Joint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {s : Scale α} {a b : α → ℝ}

variable {E : Type*}

def patch (b : α → ℝ) (u v : α × ℝ → E) (z : α × ℝ) :=
  if b z.1 ≤ z.2 then v z else u z

namespace Cut
variable (q : Cut s a b)
omit [NormedSpace ℂ X]

theorem patch_left {u v : α × ℝ → X → E}
    (h : ∀ᶠ z in (s.space X).l, u (z.1,b z.1) z.2 = v (z.1,b z.1) z.2) :
    ∀ᶠ z in (q.left.space X).l, u z.1 z.2 = patch b u v z.1 z.2 := by
  apply slices.mpr
  filter_upwards [h] with z hz t ht
  change t ∈ Icc (a z.1) (b z.1) at ht
  rcases lt_or_eq_of_le ht.2 with h' | h'
  · exact congrFun (if_neg h'.not_ge).symm _
  · subst t
    simpa only [patch,le_refl,if_true] using hz

theorem patch_right (u v : α × ℝ → X → E) :
    ∀ᶠ z in (q.right.space X).l, v z.1 z.2 = patch b u v z.1 z.2 := by
  filter_upwards [Scale.lift X q.right.on_time] with z hz
  exact congrFun (if_pos (show b z.1.1 ≤ z.1.2 from hz)).symm _

theorem size {F : Type*} [NormedAddCommGroup F] {w : (α × ℝ) × X → F}
    (hl : Bounds.Bounded (q.left.space X) w) (hr : Bounds.Bounded (q.right.space X) w) :
    Bounds.Bounded (q.full.space X) w := by
  obtain ⟨k,hk⟩ := hl
  obtain ⟨l,ht⟩ := hr
  refine ⟨max k l,q.both ?_ ?_⟩
  · filter_upwards [hk,(q.left.space X).nonneg] with z hz hn
    exact hz.trans (Scale.mono hn (le_max_left _ _))
  · filter_upwards [ht,(q.right.space X).nonneg] with z hz hn
    exact hz.trans (Scale.mono hn (le_max_right _ _))

end Cut

end
end Tidal.Strip
