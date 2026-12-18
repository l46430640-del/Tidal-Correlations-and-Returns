import Tidal.Rotate.Planar

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

namespace Rotation
variable (g : Rotation) (u : ℝ)

theorem dn : HasDerivAt g.n (-g.D u^2/2) u := by
  convert! (((g.dc u).pow 2).const_mul g.m.N).add
    (((g.ds u).pow 2).const_mul (1-g.m.N)) using 1
  simp only [D,Nat.cast_ofNat]
  ring

theorem dD : HasDerivAt g.D (g.D u*(2*g.n u-1)) u := by
  convert! (((g.dc u).const_mul (2*(2*g.m.N-1))).mul (g.ds u)) using 1
  unfold n
  linear_combination g.D u*g.circle u

def state (u : ℝ) : Polar := {g.m.state u with n := g.n u,D := g.D u}

theorem flow : Differentiates g.state (g.state u).flow u := by
  have h := g.m.flow u
  exact ⟨g.dn u,h.H,g.dD u,h.P,by simp [state,Profile.state,Polar.flow]; exact hasDerivAt_const ..,
    by simp [state,Profile.state,Polar.flow]; exact hasDerivAt_const ..,h.h,h.ζ⟩

theorem limits :
    0 ≤ g.n u ∧ g.n u ≤ 1 ∧ |g.D u| ≤ 1 ∧ |g.C u| ≤ 1 ∧ |g.S u| ≤ 1 := by
  have hn := (parameters g.m u).1
  have hp := g.m.pos
  have hc := g.circle u
  have ha : 0 ≤ g.n u := add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg _))
  have hb : g.n u ≤ 1 := by
    unfold n
    linarith only [hc,mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (g.C u)),
      mul_nonneg hp.le (sq_nonneg (g.S u))]
  refine ⟨ha,hb,?_,?_,?_⟩
  · rw [D,show 2*(2*g.m.N-1)*g.C u*g.S u = (2*g.m.N-1)*(2*g.C u*g.S u) by ring,abs_mul]
    exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
      (by rw [abs_le]; constructor <;>
        linarith only [hc,sq_nonneg (g.C u+g.S u),sq_nonneg (g.C u-g.S u)])
  all_goals apply (sq_le_one_iff_abs_le_one _).mp
  all_goals linarith only [hc,sq_nonneg (g.C u),sq_nonneg (g.S u)]

end Rotation

end
end Tidal.Zoom
