import Tidal.Homogeneous.Constants

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}

def φ (g : World) (t : ℝ) := 2 * density g t^2 * strength g t
def origin (g : World) (t : ℝ) : Turn.State :=
  ![0,0,momentum g t,log (density g t),log (φ g t)]

theorem twist_pos (g : World) (t : ℝ) : 0 < φ g t := by
  have := positive g t
  have := strong g t
  unfold φ
  positivity

theorem charge (g : World) (t : ℝ) : exp (2*twist g t) = 2*strength g t := by
  rw [twist,World.twist,mul_div_cancel₀ _ two_ne_zero,exp_add,exp_log two_pos,mul_comm]
  rfl

theorem log_twist (g : World) (t : ℝ) :
    log (φ g t) = 2*(twist g t + log (density g t)) := by
  apply exp_injective
  rw [exp_log (twist_pos ..),mul_add,exp_add,charge,two_mul (log _),exp_add,exp_log (positive ..),φ]
  ring

theorem constraint (g : World) (t : ℝ) :
    4*density g t*(energy g t-density g t) = momentum g t^2+φ g t := by
  unfold energy momentum φ
  ring

theorem value (g : World) (t : ℝ) : Turn.State.h (origin g t) = energy g t := by
  have hn := positive g t
  simp [Turn.State.h,Turn.State.n,Turn.State.φ,Turn.State.j,origin,exp_log hn,exp_log (twist_pos ..)]
  rw [← constraint,mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem strict (g : World) (t : ℝ) : momentum g t < energy g t := by
  apply lt_of_mul_lt_mul_left _ (positive g t).le
  linarith only [constraint g t,twist_pos g t,sq_nonneg (momentum g t-2*density g t)]

structure Roots (g : World) (α β : ℝ) : Prop where
  positive : 0 < β
  ordered : β < α
  sum : ∀ t, α+β = energy g t
  prod : ∀ t, 4*α*β = momentum g t^2

theorem Branch.roots (h : Branch P g) : ∃ α β, Roots g α β := by
  let H := energy g 0
  let p := momentum g 0
  have hp : 0 < p := h.p_pos _
  have he : p < H := strict g 0
  have hs : 0 < H^2-p^2 := by nlinarith
  have hh := sq_sqrt hs.le
  have hd := sqrt_pos.mpr hs
  refine ⟨(H+√(H^2-p^2))/2,(H-√(H^2-p^2))/2,
    by nlinarith,by linarith,fun t => ?_,fun t => ?_⟩
  · rw [h.H_eq t 0]; unfold H; ring
  rw [h.p_eq t 0]
  change _ = p^2
  linarith

theorem Roots.between (h : Roots g α β) (t : ℝ) : density g t ∈ Ioo β α := by
  have hh : 0 < (density g t-β)*(α-density g t) := by
    have he := constraint g t
    rw [← h.sum,← h.prod] at he
    linarith only [he,twist_pos g t]
  rcases mul_pos_iff.mp hh with h₁|h₁
  · exact ⟨sub_pos.mp h₁.1,sub_pos.mp h₁.2⟩
  linarith [h₁.1,h₁.2,h.ordered]

end
end Tidal.Homogeneous
