import Tidal.Homogeneous.Branch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}

theorem conserved {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (s t : ℝ) : f s = f t := by
  suffices he : ∀ a b, a ≤ b → f a = f b by
    rcases le_total s t with h₀|h₀
    · exact he s t h₀
    exact (he t s h₀).symm
  intro a b hab
  have h₁ := Turn.decreases hab (f := f) fun x _ => ⟨0,h x,le_rfl⟩
  have h₂ := Turn.decreases hab (f := fun u => -f u) fun x _ =>
    ⟨_,(h x).neg,by simp⟩
  exact le_antisymm (neg_le_neg_iff.mp h₂) h₁

theorem Uniform.dn (h : Uniform P g) (t : ℝ) : HasDerivAt (density g) (-(density g t)*strength g t) t := by
  apply (((hasDerivAt_id' t).neg.sub (h.ode t 0)).exp).congr_deriv
  simp [density,World.density,World.ell,l,force,pack,strength,d,b]
  ring

namespace Branch
variable (h : Branch P g)
include h

theorem dd (t : ℝ) : HasDerivAt (strength g)
    (strength g t*(2+strength g t-velocity g t^2/2)) t := by
  apply (h.ode t 1).exp.congr_deriv
  conv_lhs => arg 2; rw [h.shape t 0]
  simp [force,pack,strength,b,d]

theorem dw (t : ℝ) : HasDerivAt (velocity g) (strength g t*velocity g t) t := by
  apply (((h.ode t 2).add (h.ode t 3)).div_const 2).congr_deriv
  rw [h.shape t 0]
  simp [force,pack,strength,b,d]

theorem p_eq (s t : ℝ) : momentum g s = momentum g t := by
  refine conserved (fun t => ?_) _ _
  apply ((h.dn t).mul (h.dw t)).congr_deriv
  ring

theorem H_eq (s t : ℝ) : energy g s = energy g t := by
  refine conserved (fun t => ?_) _ _
  have hd := ((((h.dw t).pow 2).add ((h.dd t).const_mul 2)).div_const 4).const_add 1
  apply ((h.dn t).mul hd).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

theorem p_pos (t : ℝ) : 0 < momentum g t := by
  obtain ⟨s,hs⟩ := h.sign
  rw [h.p_eq t s]
  exact mul_pos (positive _ _) hs

theorem forward (t : ℝ) : 0 < velocity g t :=
  pos_of_mul_pos_right (h.p_pos t) (positive _ _).le

end Branch

end
end Tidal.Homogeneous
