import Tidal.Paths.Elapsed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

namespace Route

/-- Time left when the area is exp(-T). -/
def remaining (γ : Route) (s : Model) (a T : ℝ) :=
  limUnder atTop (γ.length s a) - γ.length s a (γ.mark a T)

theorem Runs.endpoints (h : γ.Runs s a) (hh : StrictMonoOn (γ.length s a) (Ici a)) :
    Tendsto (γ.length s a) atTop (𝓝 (limUnder atTop (γ.length s a))) ∧
    ∀ᶠ T in atTop, 0 < γ.remaining s a T := by
  obtain ⟨_,_,_,b,_,hb⟩ := focusing s (γ.T a)
  have hi (t) (ht : a < t) : γ.length s a t - γ.length s a a ≤ b := by
    rw [show γ.length s a a = 0 by simp [length],sub_zero]
    exact hb γ a t rfl (h.past t ht.le)
  obtain ⟨he,hv,_⟩ := Focus.clock_limit hh hi
  exact ⟨he,(eventually_ge_atTop (γ.T a)).mono fun _ ht =>
    sub_pos.mpr (hv _ (h.reaches ht).1)⟩

theorem Runs.ceiling (h : γ.Runs s a) (hh : StrictMonoOn (γ.length s a) (Ici a))
    (hc : Cylinder s r E J) (hy : y ∈ J) (ho : sin (r.angle y) ≠ 0)
    (hv : ∀ᶠ i in atTop, γ.x i ∈ J) :
    ∀ᶠ T in atTop, γ.remaining s a T ≤ multiplier (r.angle y)*Replica.left s y T := by
  have hl := (h.endpoints hh).1
  have hm := (hc.normal hy).lifetime.1.comp h.unbounded
  obtain ⟨i,hi⟩ := eventually_atTop.mp (hv.and ((h.unbounded.eventually (eventually_gt_atTop E)).and
    (h.unbounded.eventually (eventually_ge_atTop (r.clock r.o.a)))))
  filter_upwards [h.late.eventually (eventually_ge_atTop i),eventually_ge_atTop (γ.T a)]
    with T ht ht'
  obtain ⟨hj,he⟩ := h.reaches ht'
  unfold remaining Replica.left
  apply le_of_tendsto_of_tendsto (hl.sub_const _) ((hm.sub_const _).const_mul _)
  filter_upwards [eventually_ge_atTop (γ.mark a T)] with t hu
  have h₁ := (h.segment hj hu).width (y := y) (K := multiplier (r.angle y))
    (fun j hj' => by
      obtain ⟨hx,h₁,h₂⟩ := hi j (ht.trans hj'.1)
      exact bound hc hy ho hx h₁ h₂)
  rw [he] at h₁
  change γ.length s a t - _ ≤ _
  rw [← h.add hj hu,add_sub_cancel_left]
  exact h₁

end Route

end
end Tidal.Paths
