import Tidal.Causal.Extent

open Set Filter Topology Real
namespace Tidal.Causal
noncomputable section
open Tidal.Frame Turn Shadow Tidal.Data Tidal.Domain MeasureTheory
open scoped Classical ContDiff

variable {A B β r C c x v : ℝ} {o : Orbit} {g : Weaver.Metric}
namespace Window

variable (w : Window g o C β r c) (ha : o.T o.a ≤ A) (hs : Clear β r (A,x))
include w ha hs

theorem interior (hv : |v| ≤ 1) (hb : A ≤ B) :
    Clear β r (B,angle o A x v B) := by
  apply barrier (T := id) hb contDiff_id.contDiffOn.absolutelyContinuousOnInterval
    (smooth_angle o A x v).contDiffOn.absolutelyContinuousOnInterval w.sign
  · rw [zero_angle]; exact hs
  refine .of_forall fun t ht _ => ?_
  rw [(dangle _ _ _ _ _).deriv,abs_mul,abs_of_pos (positive o t),
    (hasDerivAt_id t).deriv,mul_one]
  change _ ≤ exp (-(t/2))
  rw [show -(t/2) = (-1/2)*t by ring]
  exact (mul_le_of_le_one_left (positive _ _).le hv).trans (envelope w.controlled (ha.trans ht.1))

theorem null (hv : |v| ≤ 1) (hb : A ≤ B) :
    let p := event o A x v B
    let d := tangent g p (v*radialSpeed o B)
    Frame.inner (Vacuum.eval g p d) (Vacuum.eval g p d) = Vacuum.N g p^2*(v^2-1) := by
  have he := w.agrees (ha.trans hb) (w.interior ha hs hv hb)
  have hh := tangent_norm w.regular (Weaver.radius_pos (B,angle o A x v B)) v
  rw [he] at hh
  exact hh

theorem ray (hv : |v| ≤ 1) (hb : A ≤ B) : Ray g id (angle o A x v) A B := by
  refine ⟨hb,contDiff_id.contDiffOn.absolutelyContinuousOnInterval,
    (smooth_angle _ _ _ _).contDiffOn.absolutelyContinuousOnInterval,.of_forall fun t ht => ?_⟩
  refine ⟨tangent g (event o A x v t) (v*radialSpeed o t),(hasDerivAt_id t).deriv.symm,
    (dangle _ _ _ _ _).deriv.symm,zero_le_one,?_⟩
  erw [w.null ha hs hv ht.1]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith [abs_le.mp hv])

theorem sharp (hb : A ≤ B) :
    IsGreatest {d | ∃ θ, Ray g id θ A B ∧ θ A = x ∧ d = |θ B-x|} (radius o A B) := by
  have hp : 0 ≤ radius o A B := intervalIntegral.integral_nonneg hb fun _ _ => (positive _ _).le
  refine ⟨⟨_,w.ray ha hs (le_of_eq (abs_one : |(1:ℝ)| = 1)) hb,zero_angle _ _ _ _,?_⟩,?_⟩
  · simp [angle,abs_of_nonneg hp]
  rintro _ ⟨θ,hθ,rfl,rfl⟩
  exact w.extent hθ ha hs

end Window

end
end Tidal.Causal
