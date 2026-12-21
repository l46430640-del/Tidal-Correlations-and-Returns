import Tidal.Amplify.Speed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Amplify
noncomputable section
open scoped NNReal

open Weighted Real AreaWave
open scoped ContDiff ENat
variable {U Z J C E w x : ℝ} {k : ℕ} {f g : Row}

def rhs (f : Row) (i : Fin 6) (y : ℝ) := src f i y-vel f i y*deriv (col f i) y

def residual (f g : Row) (i : Fin 6) (x y : ℝ) :=
  rhs f i y-rhs g i y+vel f i x*deriv (col f i-col g i) y

theorem Background.constant (h : Background w k x C U Z J g) (i : Fin 6) (y : ℝ) :
    vel g i y = vel g i x := by
  unfold vel AreaWave.speeds; rw [h.fixed 0 (by decide)]

theorem Background.estimate (h : Background w k x C U Z J g) (hi : Input C U Z J E)
    (hd : Delta w k x E f g) (hw : 0 < w) (he : E ≤ w)
    (hf : ∀ i, Differentiable ℝ (col f i)) (hg : ∀ i, Differentiable ℝ (col g i))
    (i : Fin 6) :
    Control w k x (residual f g i x) (total k C * Exposure.coeff U Z J * E) := by
  obtain ⟨hp,hv⟩ := h.speeds hi hd i
  have ht := (hv.transport (hd i) (h.grad i) hw hp (fun y =>
    speed_diff f g x y i)).mono (hi.comm hw he k)
  have hb := (h.source hi hd i).sub ht
  have hl : 22*unitCost k C U Z J E+(C+2)*unitCost k C U Z J E =
      total k C*Exposure.coeff U Z J*E := by unfold unitCost total; ring
  apply (hb.mono hl.le).cong
  filter_upwards with y
  simp only [residual,rhs,Pi.sub_apply,h.constant i y,deriv_sub (hf i y) (hg i y)]
  ring

end
end Tidal.Amplify
