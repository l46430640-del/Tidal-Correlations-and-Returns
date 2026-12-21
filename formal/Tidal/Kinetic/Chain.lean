import Tidal.Kinetic.Multiplier

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {N V S P : ℝ → ℝ} {a b z : ℝ}

theorem chain_bound (h : Critical q) (hN : HasDerivAt N a t) (ha : a ≤ 0) (hn : 0 < N t)
    (hS : HasDerivAt S (P t) t) (hs : 0 < S t)
    (hP : HasDerivAt P b t) (hb : S t*b ≤ P t^2-V t^2)
    (hV : HasDerivAt V z t) (hz : z ≤ 0) (hv : 0 < V t)
    (hl : -q < P t/V t) (hu : P t/V t < 1) :
    ∃ d, HasDerivAt (fun u => N u*S u*V u*clipped q (P u/V u)) d t ∧
      d ≤ N t*(P t^2-q^2*V t^2) := by
  let X := fun u => P u/V u
  have he : X t*V t = P t := div_mul_cancel₀ _ hv.ne'
  obtain ⟨v,hx⟩ : ∃ v, HasDerivAt X v t := ⟨_,hP.div hV hv.ne'⟩
  have hv' : v*V t+X t*z = b := by
    have hg : (fun u => X u*V u) =ᶠ[𝓝 t] P :=
      (hV.continuousAt.eventually_ne hv.ne').mono fun _ hi => div_mul_cancel₀ _ hi
    exact (hx.mul hV).unique (hP.congr_of_eventuallyEq hg)
  have hF := (h.unclipped (x := X t) hl hu).comp t hx
  refine ⟨_,((hN.mul hS).mul hV).mul hF,?_⟩
  change ((a*S t+N t*P t)*V t + N t*S t*z)*clipped q (X t) +
    N t*S t*V t*(slope q (X t)*v) ≤ _
  rw [clipped,if_pos hu,max_eq_right hl.le]
  have hf := (h.range hl.le hu).1
  have hi := (h.bounds hl.le hu).1
  have h₀ : a*S t*V t*profile q (X t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ha hs.le) hv.le) hf
  have h₁ : z*(profile q (X t)-X t*slope q (X t)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr (h.weight hl.le hu))
  have h₂ : S t*b*slope q (X t) ≤ (P t^2-V t^2)*slope q (X t) :=
    mul_le_mul_of_nonneg_right hb hi
  have ho := ode (x := X t) ⟨h.neg.1.trans hl,hu⟩ q
  calc
    _ ≤ N t*(P t*V t*profile q (X t)+(P t^2-V t^2)*slope q (X t)) := by
      rw [← hv'] at h₂
      linarith only [h₀,mul_nonpos_of_nonneg_of_nonpos (mul_pos hn hs).le h₁,
        mul_le_mul_of_nonneg_left h₂ hn.le]
    _ = _ := by
      rw [← he]
      linear_combination N t * V t^2 * ho

end
end Tidal.Kinetic
