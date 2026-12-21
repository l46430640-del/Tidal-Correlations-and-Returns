import Tidal.Landing.Uniform
import Tidal.Landing.End

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Takeoff Realize
variable {α β : Type*} {s : Bounds.Scale α} {t : Bounds.Scale β}
  {A d n g σ : α → ℝ} {V L J : Set ℝ} {o : Orbit} {C κ ν q δ G : ℝ} {m : ℕ}
variable {y τ : ℕ → ℝ} {b : Bounds.Scale ℕ}

/-- Uniform accuracy for the same choice of models, even at a
rationally prescribed limiting parameter. -/
theorem Chosen.tracking (h : Chosen o κ ν m q y τ b)
    (hl : IsCompact L) (hp : ∀ θ ∈ L, sin θ ≠ 0) (ho : IsOpen J) (hj : q ∈ J) :
    ∀ᶠ l in atTop, ∀ θ ∈ L, ∀ u : ℝ,
      |u - Realize.goal (encode m (original o ν (y l) θ) (twist o (y l)))| ≤ b.size (-1) l →
        u ∈ J := by
  have he := transfer h.data (Strip.base_over b fun _ => L)
  have ha : ∀ᶠ z in (Strip.clock b fun _ => L).l, z.2 ∈ L :=
    Strip.during.mpr (.of_forall fun _ _ hz => hz)
  have ht := (he.slice hl hp ha).target ho (by
    intro v hv
    have hh : v.2.1 = endSpeed m q := hv.2.1
    rwa [hh,show (endSpeed m q - m)/2 = q by unfold endSpeed; ring])
  have hu := Strip.during.mp ht
  rw [h.index] at hu
  have hg := h.data.leg
  rw [h.index] at hg
  filter_upwards [hu,h.actual,hg] with l hv hm hd θ hθ
  unfold original
  rw [hm.2.1,hm.2.2,circle_eq hd.2.2 hd.2.1.ne']
  exact hv θ hθ

end
end Tidal.Landing
