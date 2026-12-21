import Tidal.Volterra.Evaluate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : Trajectory P} {X : Trajectory E}
  {U : Set (P × E)} {f : P × E → E}

variable {Λ : E →L[ℝ] E →L[ℝ] ℝ} {H : P × E → ℝ} {a : P} {z : E}


/-- Hamilton's equations expressed by a bilinear potential for the
constant symplectic form. The first variable is prescribed along the path. -/
structure Generates (Λ : E →L[ℝ] E →L[ℝ] ℝ) (U : Set (P × E)) (H : P × E → ℝ)
    (f : P × E → E) : Prop where
  regular : IsOpen U
  energy : ContDiffOn ℝ ∞ H U
  field : ContDiffOn ℝ ∞ f U
  identity : ∀ a z, (a,z) ∈ U → ∀ v, tangent H a z v = Λ v (f (a,z)) - Λ (f (a,z)) v

def action (Λ : E →L[ℝ] E →L[ℝ] ℝ) (H : P × E → ℝ) (f : P × E → E) (y : P × E) :=
  H y - Λ y.2 (f y)

theorem partial_derivative {g : P × E → F} (hu : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hz : (a,z) ∈ U) :
    HasFDerivAt (fun x => g (a,x)) (tangent g a z) z := by
  have hd := ((hg.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hh : HasFDerivAt (fun x : E => (a,x)) (ContinuousLinearMap.inr ℝ P E) z :=
    (hasFDerivAt_const a z).prodMk (hasFDerivAt_id z)
  exact hd.comp z hh

namespace Generates
variable (h : Generates Λ U H f)
include h

theorem cost_smooth : ContDiffOn ℝ ∞ (action Λ H f) U :=
  h.energy.sub ((Λ.contDiff.comp_contDiffOn contDiffOn_snd).clm_apply h.field)

theorem work (hz : (a,z) ∈ U) (v : E) :
    tangent (action Λ H f) a z v = -(Λ (f (a,z)) v + Λ z (tangent f a z v)) := by
  have hd := (partial_derivative h.regular h.energy hz).sub
    ((Λ.hasFDerivAt (x := z)).clm_apply (partial_derivative h.regular h.field hz))
  have he := (partial_derivative h.regular h.cost_smooth hz).unique hd
  rw [he]
  change tangent H a z v - (Λ z (tangent f a z v) + Λ v (f (a,z))) = _
  rw [h.identity a z hz]
  ring

theorem symmetric (hz : (a,z) ∈ U) (v w : E) :
    (Λ.flip-Λ) (tangent f a z v) w = (Λ.flip-Λ) (tangent f a z w) v := by
  let B := Λ.flip-Λ
  have hd : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun u => H (a,u)) (B (f (a,y))) y := by
    have hc : Continuous (fun u : E => (a,u)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.continuousAt (x := z)) (h.regular.mem_nhds hz)] with y hy
    rw [show B (f (a,y)) = tangent H a y by
      ext u; exact (h.identity a y hy u).symm]
    exact partial_derivative h.regular h.energy hy
  exact second_derivative_symmetric_of_eventually_of_real hd
    (B.hasFDerivAt.comp z (partial_derivative h.regular h.field hz)) v w

end Generates

end
end Tidal.Volterra
