import Tidal.Rotate.Rates

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

namespace Rotation

/-! K' = [Ω,K] in the rotating frame. The two equations for
the rows prove constancy of K in the unrotated frame. -/

variable (g : Rotation) (u v w : ℝ)

def first (u v w : ℝ) := g.f u*(g.c*v-g.s*w)
def second (u v w : ℝ) := g.j u*(g.s*v+g.c*w)
def Y (u v w : ℝ) := g.C u*g.first u v w + g.S u*g.second u v w
def B (u v w : ℝ) := -g.S u*g.first u v w + g.C u*g.second u v w

theorem initial : g.Y 0 v w = v ∧ g.B 0 v w = w := by
  simp only [Y,B,g.start.2.1,g.start.2.2,first,second,f,j,mul_zero,exp_zero]
  exact ⟨by linear_combination v*g.unit,by linear_combination w*g.unit⟩

theorem dfirst :
    HasDerivAt (fun t => g.first t v w) (-g.m.N*g.first u v w) u := by
  simpa only [first,mul_assoc] using! (g.df u).mul_const (g.c*v-g.s*w)

theorem dsecond :
    HasDerivAt (fun t => g.second t v w) (-(1-g.m.N)*g.second u v w) u := by
  simpa only [second,mul_assoc] using! (g.dj u).mul_const (g.s*v+g.c*w)

theorem dY :
    HasDerivAt (fun t => g.Y t v w) (-g.n u*g.Y u v w+g.D u*g.B u v w) u := by
  convert! (((g.dc u).mul (g.dfirst u v w)).add ((g.ds u).mul (g.dsecond u v w))) using 1
  simp only [Y,B,n,D]
  linear_combination -(g.m.N*g.C u*g.first u v w+(1-g.m.N)*g.S u*g.second u v w)*g.circle u

theorem dB :
    HasDerivAt (fun t => g.B t v w) ((g.n u-1)*g.B u v w) u := by
  convert! (((g.ds u).neg.mul (g.dfirst u v w)).add ((g.dc u).mul (g.dsecond u v w))) using 1
  simp only [B,n,D,Pi.neg_apply]
  linear_combination ((1-g.m.N)*(-g.S u)*g.first u v w+g.m.N*g.C u*g.second u v w)*g.circle u

theorem triangular :
    g.Y u v w = g.length u*v + g.Y u 0 1*w ∧
      g.B u v w = g.B u 0 1*w := by
  have h := g.pos u
  simp only [Y,B,C,S,first,second]
  have he := g.square u
  unfold a b at he ⊢
  constructor <;> field_simp
  · linear_combination -v*he
  ring

theorem bottom : g.B u 0 1 = g.f u*g.j u/g.length u := by
  have h := g.pos u
  simp only [B,C,S,first,second,a,b]
  field_simp
  linear_combination g.f u*g.j u*g.unit

theorem bottom_pos : 0 < g.B u 0 1 := by
  rw [g.bottom]; exact div_pos (mul_pos (g.fpos u) (g.jpos u)) (g.pos u)

def drift (u : ℝ) := g.m.P*(g.Y u 0 1/g.B u 0 1)

theorem dbeta : HasDerivAt g.drift (g.m.P*g.D u-g.drift u*(2*g.n u-1)) u := by
  convert! (((g.dY u 0 1).div (g.dB u 0 1) (g.bottom_pos u).ne').const_mul g.m.P) using 1
  have := g.bottom_pos u
  rw [drift]
  field_simp
  ring

theorem reduced :
    g.ρ u*(g.m.P*g.Y u v w - g.drift u*g.B u v w) = g.m.P*v := by
  rw [ρ,drift,(g.triangular u v w).1,(g.triangular u v w).2]
  have := g.pos u
  have := g.bottom_pos u
  field_simp
  ring

end Rotation

end
end Tidal.Zoom
