import Tidal.Volterra.Hamilton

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


variable [CompleteSpace E] {S : E → Trajectory E}


/-- Canonical transformation with the sign appropriate for proper time. -/
structure Exact (Λ : E →L[ℝ] E →L[ℝ] ℝ) (M : E → E) (A : E → ℝ) (z : E) : Prop where
  smooth : ContDiffAt ℝ ∞ M z
  clock : ContDiffAt ℝ ∞ A z
  primitive : ∀ v, fderiv ℝ A z v = Λ z v - Λ (M z) (fderiv ℝ M z v)
  symplectic : ∀ v w, (Λ.flip-Λ) (fderiv ℝ M z v) (fderiv ℝ M z w) = (Λ.flip-Λ) v w

namespace Family
variable (s : Family p U f z S) (h : Generates Λ U H f)
include s h

theorem form (v w : E) (t : unitInterval) :
    (Λ.flip-Λ) (fderiv ℝ S z v t) (fderiv ℝ S z w t) = (Λ.flip-Λ) v w := by
  let B := Λ.flip-Λ
  let V := fderiv ℝ S z v
  let W := fderiv ℝ S z w
  let b : Trajectory ℝ := ⟨fun u => B (V u) (W u),by fun_prop⟩
  obtain ⟨hv,dv⟩ := s.variational h.regular h.field v
  obtain ⟨hw,dw⟩ := s.variational h.regular h.field w
  have hb : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt (extend b) 0 u := by
    intro u hu
    apply ((B.hasFDerivAt.comp_hasDerivAt u (dv u hu)).clm_apply (dw u hu)).congr_deriv
    have hp : (extend p u, extend (S z) u) ∈ U :=
      s.solves.1 (projIcc _ _ zero_le_one u)
    change B (tangent f _ _ (extend V u)) (extend W u) +
      B (extend V u) (tangent f _ _ (extend W u)) = 0
    rw [show B (tangent f _ _ (extend V u)) (extend W u) = B (tangent f _ _ (extend W u))
      (extend V u) from h.symmetric hp _ _]
    exact (show ∀ a b, B a b+B b a = 0 from fun a b => by
      change (Λ b a-Λ a b)+(Λ a b-Λ b a) = 0
      abel) _ _
  exact (origin hb t).trans (congrArg₂ (fun x y => B x y) hv hw)

theorem clock (v : E) (t : unitInterval) :
    fderiv ℝ (atDate (accumulated p (action Λ H f) S) t) z v =
      Λ z v - Λ (S z t) (fderiv ℝ S z v t) := by
  let V := fderiv ℝ S z v
  let b : Trajectory ℝ := ⟨fun u => -Λ (S z u) (V u),by fun_prop⟩
  let Y := operator (linearize p (action Λ H f) (S z)) V
  obtain ⟨hv,dv⟩ := s.variational h.regular h.field v
  have hb : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt (extend b) (extend Y u) u := by
    intro u hu
    have dx := s.solves.along h.field.continuousOn hu
    apply (((Λ.hasFDerivAt.comp_hasDerivAt u dx).clm_apply (dv u hu)).neg).congr_deriv
    have hp : (extend p u,extend (S z) u) ∈ U := s.solves.1 (projIcc _ _ zero_le_one u)
    have he := linearize_apply h.regular h.cost_smooth s.solves.1 (projIcc _ _ zero_le_one u)
    exact (h.work hp (extend V u)).symm.trans
      (congrArg (fun A : E →L[ℝ] ℝ => A (extend V u)) he.symm)
  rw [s.density h.regular h.cost_smooth,fundamental hb]
  change -Λ (S z t) (V t) - -Λ (S z 0) (fderiv ℝ S z v 0) = _
  rw [s.solves.start,hv]
  change _ = Λ z v - Λ (S z t) (V t)
  ring

theorem exact_flow (t : unitInterval) :
    Exact Λ (atDate S t) (atDate (accumulated p (action Λ H f) S) t) z := by
  obtain ⟨hd,he⟩ := evaluation s.smooth t
  have hc := (s.accumulate h.regular h.cost_smooth).1
  refine ⟨hd,(evaluation hc t).1,?_,?_⟩
  · intro v; rw [he]; exact s.clock h v t
  intro v w
  rw [he,he]
  exact s.form h v w t

end Family

end
end Tidal.Volterra
