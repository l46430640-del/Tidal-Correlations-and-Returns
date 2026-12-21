import Tidal.ClockLimit.Read

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

variable {X : Type} [TopologicalSpace X] {S : Set X}

theorem compact (hs : IsCompact S) {P : ι → X → Prop}
    (hp : ∀ x ∈ S, ∀ᶠ y in l ×ˢ 𝓝[S] x, P y.1 y.2) : ∀ᶠ i in l, ∀ x ∈ S, P i x := by
  refine hs.induction_on (p := fun U => ∀ᶠ i in l, ∀ x ∈ U, P i x)
    (.of_forall fun _ _ hx => hx.elim) ?_ ?_ ?_
  · intro U V hu hv
    exact hv.mono fun _ hi x hx => hi x (hu hx)
  · intro U V hu hv
    exact (hu.and hv).mono fun _ hi x hx => hx.elim (hi.1 x) (hi.2 x)
  intro x hx
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp (hp x hx)
  refine ⟨V,hV,?_⟩
  exact (show ∀ᶠ i in l, i ∈ U from hU).mono fun i hi y hy =>
    h (show (i,y) ∈ U ×ˢ V from ⟨hi,hy⟩)

theorem paired {A B : ℝ} {f g u v : ℝ → ℝ}
    (hf : ∀ x ∈ Icc A B, HasDerivAt f (u x) x)
    (hg : ∀ x ∈ Icc A B, HasDerivAt g (v x) x)
    (ha : f A = g A) (h : ∀ x ∈ Icc A B, dist (u x) (v x) < ε)
    (ht : t ∈ Icc A B) : dist (f t) (g t) ≤ ε*(t-A) := by
  have hc := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x => f x-g x) (f' := fun x => u x-v x)
    (fun x hx => ((hf x hx).sub (hg x hx)).hasDerivWithinAt)
    (C := ε) (fun x hx => (dist_eq_norm (u x) (v x)) ▸ (h x (Ico_subset_Icc_self hx)).le) t ht
  simpa only [ha,sub_self,sub_zero,dist_eq_norm] using hc

end
end Tidal.ClockLimit
