import Tidal.Replica.Tides

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

theorem independent {f g F G : Point → ℝ} {e : Point → Point} {c : ℝ}
    (he : DifferentiableAt ℝ e p) (hF : DifferentiableAt ℝ F (e p))
    (hG : DifferentiableAt ℝ G (e p))
    (hf : f =ᶠ[𝓝 p] fun x => c * (F ∘ e) x) (hg : g =ᶠ[𝓝 p] fun x => c * (G ∘ e) x)
    (hl : LinearIndependent ℝ ![fderiv ℝ f p,fderiv ℝ g p]) :
    LinearIndependent ℝ ![fderiv ℝ F (e p),fderiv ℝ G (e p)] := by
  rw [LinearIndependent.pair_iff] at hl ⊢
  intro a b ha
  apply hl a b
  have eq (v : Point) : a*fderiv ℝ F (e p) v + b*fderiv ℝ G (e p) v = 0 :=
    congrArg (fun L : Point →L[ℝ] ℝ => L v) ha
  rw [hf.fderiv_eq,hg.fderiv_eq,fderiv_const_mul (hF.comp p he),
    fderiv_const_mul (hG.comp p he),fderiv_comp p hF he,fderiv_comp p hG he]
  apply ContinuousLinearMap.ext
  intro z
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,zero_apply]
  linear_combination c * eq (fderiv ℝ e p z)

end
end Tidal.Replica
