import Tidal.Focus.Steering

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

namespace Strip

/-- The two velocities are normalized by the base lapse.
Both positions are free and both endpoint momenta vanish. -/
structure Longest (s : Strip) (x p : V) : Prop where
  start : p 0 = 0
  trip : s.Trip x (lateral p) (vertical p)
  law : s.Adjoint x (lateral p) (vertical p) p
  dominates : ∀ y u v : V, s.Trip y u v → s.length y v ≤ s.length x (vertical p)

/-- Compact control classes suffice. Irrespective of their initial
modulus, all their maximizers lie in one common Lipschitz class. -/
theorem longest (hp : s.Period P) : ∃ x p, s.Longest x p := by
  obtain ⟨k,hk,hp'⟩ := hp.adjoint
  have hh (r f : V) : ∃ x p, s.Max x (lateral p) (vertical p) r f k ∧
      s.Adjoint x (lateral p) (vertical p) p ∧ p 0 = 0 ∧
      Mod 0 k (lateral p) ∧ Mod 0 k (vertical p) := by
    obtain ⟨x,u,v,h,hi,hu,hv⟩ := maximum hp r f hk
    obtain ⟨p,ha,hb⟩ := hp' x u v h.1 hi
    obtain ⟨h₀,rfl,rfl⟩ := h.normal hu hv ha hb
    have hs := regular ha.rate hb
    exact ⟨x,p,h,ha,h₀,hs.1.modulus _,hs.2.modulus _⟩
  obtain ⟨x,p,h,ha,h₀,_⟩ := hh 0 0
  refine ⟨x,p,h₀,h.1,ha,fun y u v ht => ?_⟩
  obtain ⟨z,q,hz,_,_,hu,hv⟩ := hh u v
  have he (u : V) : Mod u k u := fun _ _ => le_add_of_nonneg_right (by positivity)
  exact (hz.2 y u v ht (he u) (he v)).trans (h.2 _ _ _ hz.1 hu hv)

end Strip

end
end Tidal.Focus
