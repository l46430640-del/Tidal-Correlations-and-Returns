import Tidal.Transport.Flow
import Tidal.Transport.Forms
import Tidal.Optical.Finite

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)

variable {F M : Space → Space} {A B : Space → ℝ}

/-- Both the action and the symplectic form descend through the same
constant multiplier. -/
theorem descend (h : Exact Optical.form F A (encode s r z))
    (hf : ∀ y, encode s r (M y) = F (encode s r y))
    (ha : ∀ y, factor s r*B y = A (encode s r y)) :
    Exact Optical.form M B z := by
  have he := smooth_encode s r
  have hd := he.differentiable (by simp)
  have hk := (factor_pos s r).ne'
  have hm : ContDiffAt ℝ ∞ M z := by
    have hi : M = decode s r ∘ (F ∘ encode s r) :=
      funext fun y => by simp [← hf]
    rw [hi]
    exact (smooth_decode s r).contDiffAt.comp z (h.smooth.comp z he.contDiffAt)
  have hb : ContDiffAt ℝ ∞ B z := by
    have hi : B = fun y => (A ∘ encode s r) y/factor s r :=
      funext fun y => by rw [Function.comp_apply,← ha,mul_div_cancel_left₀ _ hk]
    rw [hi]
    exact (h.clock.comp z he.contDiffAt).div_const _
  have hv (v : Space) :
      fderiv ℝ (encode s r) (M z) (fderiv ℝ M z v) =
        fderiv ℝ F (encode s r z) (fderiv ℝ (encode s r) z v) := by
    have hh : encode s r ∘ M = F ∘ encode s r := funext hf
    have hi := congrArg (fun f => fderiv ℝ f z v) hh
    rwa [fderiv_comp z (hd _) (hm.differentiableAt (by simp)),
      fderiv_comp z (h.smooth.differentiableAt (by simp)) (hd _)] at hi
  refine ⟨hm,hb,fun v => ?_,fun v w => ?_⟩
  · have h₁ := (hb.differentiableAt (by simp)).hasFDerivAt.const_mul (factor s r)
    have h₂ := (h.clock.differentiableAt (by simp)).hasFDerivAt.comp z (hd z).hasFDerivAt
    rw [show (fun y => factor s r*B y) = A ∘ encode s r from funext ha] at h₁
    have hi : factor s r * fderiv ℝ B z v =
        fderiv ℝ A (encode s r z) (fderiv ℝ (encode s r) z v) :=
      DFunLike.congr_fun (h₁.unique h₂) v
    apply mul_left_cancel₀ hk
    rw [hi,h.primitive,← hf,← hv,one_form,one_form,mul_sub]
  apply mul_left_cancel₀ hk
  rw [← two_form s r (M z),hv,hv,h.symplectic,two_form]

namespace Radial
variable (h : Radial s r)
include h

theorem finite (hT : s.A ≤ T) (z : Space) :
    Exact Optical.form (flow s T) (fun y => age s y T) z := by
  have ht := h.nonneg T
  apply descend (Optical.finite h.zero ht r.offset (encode s r z))
  · intro y
    simpa only [h.earlier hT] using h.conjugate ht y
  intro y
  simpa only [h.earlier hT] using h.clock ht y

end Radial

end
end Tidal.Transport
