import Tidal.Dilation.Coframe
import Tidal.Paths.Length
import Tidal.Disk.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Dilation
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame Quadrature
open scoped ContDiff Classical

variable {s m : Model} {a b c d k t x y : ℝ} {p : Point} {u v : Frame.Vector}

open Paths
variable {γ : Route}

def project (s m : Model) (k : ℝ) (γ : Route) : Route :=
  ⟨γ.T,γ.x,fun t => k*γ.y t+shift s m k 0 (γ.x t),fun t => k*γ.z t+shift s m k 1 (γ.x t)⟩

theorem shift_ac (s m : Model) (k : ℝ) (i : Fin 2) {f : ℝ → ℝ}
    (h : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => shift s m k i (f t)) a b := by
  obtain ⟨K,hK⟩ := (shift_smooth s m k i).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_uIcc.image_of_continuousOn h.continuousOn)
  exact Disk.ac_comp h hK fun t ht => mem_image_of_mem _ ht

theorem tangent (s m : Model) (k : ℝ) (h : γ.Causal m a b) :
    ∀ᵐ t : ℝ, t ∈ Icc a b →
      (project s m k γ).vector t = push s m k (γ.x t) (γ.vector t) := by
  filter_upwards [h.first.ae_differentiableAt,h.second.ae_differentiableAt,
    h.position.ae_differentiableAt] with t hy hz hx ht
  rw [← uIcc_of_le h.order] at ht
  have hd (i) := (shift_diff s m k i _).comp t (hx ht).hasDerivAt
  have h₁ := (((hy ht).hasDerivAt.const_mul k).add (hd 0)).deriv
  have h₂ := (((hz ht).hasDerivAt.const_mul k).add (hd 1)).deriv
  simp only [Route.vector,project,push]
  exact congrArg₂ (fun e f => Frame.Vector.mk (deriv γ.T t) e f (deriv γ.x t)) h₁ h₂

theorem Related.dilation (h : Related s m k) (hc : γ.Causal m a b) :
    ∀ᵐ t : ℝ, t ∈ Icc a b →
      let β := project s m k γ
      s.metric (β.point t) (β.vector t) (β.vector t) =
        k^2*m.metric (γ.point t) (γ.vector t) (γ.vector t) := by
  filter_upwards [tangent s m k hc] with t ht hh
  dsimp only
  rw [ht hh]
  exact h.metric (γ.point t) _ _

end
end Tidal.Dilation
