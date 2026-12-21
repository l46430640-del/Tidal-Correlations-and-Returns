import Tidal.SliceRank.Label

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Replica Geometry
variable {g : Model} {r : Reference} {a b A d : ℝ} {F G : Quadrature.World}

theorem arc (h : ∀ x ∈ Ioo a b, sin (r.angle x) ≠ 0) :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, Circuit.turn (r.angle x) = Circuit.turn (r.angle y) → x = y := by
  have main (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (hlt : u < v)
      (he : Circuit.turn (r.angle u) = Circuit.turn (r.angle v)) : False := by
    rw [Circuit.parts,Circuit.parts] at he
    have hd := congrArg Complex.re he
    change cos (r.angle u) = cos (r.angle v) at hd
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_zero (f := fun x => cos (r.angle x))
      (f' := fun x => -sin (r.angle x)*exp r.κ) hlt (Real.continuous_cos.comp r.continuous).continuousOn hd
      (fun x _ => (r.angle_diff x).cos)
    exact mul_ne_zero (neg_ne_zero.mpr (h z ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩)) (exp_pos r.κ).ne' hz'
  intro x hx y hy he
  exact le_antisymm (not_lt.mp (fun hlt => main y x hy hx hlt he.symm))
    (not_lt.mp fun hlt => main x y hx hy hlt he)

/-- The same exceptional-set bound on the whole protected interval, even
when the radial wavelength differs from the circumference of the torus. -/
theorem patch (h : Insertion.Split g.P A d F G g.g) :
    ∃ E ≥ A, ∀ T > E, ∃ D : Finset ℝ, D.card ≤ 6 ∧ ∀ x ∈ Ioo (2*d) (g.P-2*d), x ∉ D →
      LinearIndependent ℝ ![fderiv ℝ (fun q => (g.scalar q).re) (T,x),
        fderiv ℝ (fun q => (g.scalar q).im) (T,x)] := by
  obtain ⟨r,C,hr⟩ := typical h.reference
  obtain ⟨E,hE,hg,_⟩ := h.protects
  have hc := hr.represents.protected (s := g) (J := Ioo (2*d) (g.P-2*d))
    (fun t ht x hx => hg t ht x (Ioo_subset_Icc_self hx))
  have hi : Ioo (2*d) (g.P-2*d) ⊆ Ioo 0 g.P :=
    Ioo_subset_Ioo (by linarith [h.margin]) (by linarith [h.margin])
  refine ⟨_,hE.trans (le_max_left E (r.clock r.o.a)),fun T ht => ?_⟩
  exact cylinder id (arc (fun x hx => hr.off x (hi hx))) hc (le_max_right ..) isOpen_Ioo ht

end
end Tidal.SliceRank
