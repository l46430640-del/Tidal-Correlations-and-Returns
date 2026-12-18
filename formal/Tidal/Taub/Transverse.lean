import Tidal.Taub.Arc

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

open Tides

namespace Transition
variable {m : Profile} {q k a b : ℝ}

def scale (m : Profile) (q a b u : ℝ) :=
  let Y := side m a b u
  let X := q^2
  let D := ((X-Y)^2+(X-1)^2+(Y-1)^2)/2
  (27/4)*((m.Z u).im*(a-b)/(b*(1-2*m.y u)))*(X-1)*(X*Y+X+Y)/D^3

variable (e : Transition m q k a b)
include e

theorem factor (u : ℝ) :
    (Tides.S (m.state u)).im =
      scale m q a b u*(q^2-side m a b u)*(side m a b u-1) := by
  obtain ⟨_,_,hx,hy,hi,hp⟩ := Cuts.geometry e.positive
    (e.gaps.1.trans e.gaps.2) e.sum (e.norm u)
  have hd := Cuts.denom (Cuts.mu a b (m.Z u))
  rw [e.S_eq,hp,Cuts.factor,show Cuts.D (Cuts.mu a b (m.Z u)) = _ from
    (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans hd)]
  rw [hx,hy,hi,e.ratio]
  simp only [scale,side,Profile.Z]
  ring

theorem decrease (u : ℝ) : ∃ d < 0, HasDerivAt (side m a b) d u := by
  obtain ⟨hy,hz⟩ := e.dy u
  have hb := e.positive
  have hh : 0 < 1-2*m.y u := by linarith only [(e.bounds u).2,e.small]
  have he : 1-4*a*b = (a-b)^2 := by linear_combination -(a+b+1)*e.sum
  have hp : 0 < 1-4*a*b := he.symm ▸ sq_pos_of_pos (sub_pos.mpr (e.gaps.1.trans e.gaps.2))
  refine ⟨-(2*(1-4*a*b)*(2*m.zeta u^2))/(b*(1-2*m.y u)^2),
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity),?_⟩
  convert! ((hy.const_mul 4).const_sub (1+4*a*b)).div
    (((hy.const_mul 2).const_sub 1).const_mul b) (mul_pos hb hh).ne' using 1
  field_simp
  ring

theorem coefficient (u : ℝ) : scale m q a b u ≠ 0 ∧
    DifferentiableAt ℝ (scale m q a b) u := by
  have hg := sub_pos.mpr (e.gaps.1.trans e.gaps.2)
  have hb := e.positive
  have ht : 0 < 1-2*m.y u := by linarith only [(e.bounds u).2,e.small]
  have hq := one_lt_pow₀ e.ordered (by decide : 2 ≠ 0)
  have hp := sub_pos.mpr hq
  have hs : 0 ≤ side m a b u := by rw [← (e.arc u).2.2]; positivity
  have hl : 0 < (q^2-side m a b u)^2+(q^2-1)^2+(side m a b u-1)^2 := by positivity
  have hy := (e.dy u).1.differentiableAt
  have hz : DifferentiableAt ℝ m.zeta u := (((m.dh u).2.const_mul m.P).div_const 2).differentiableAt
  obtain ⟨_,_,hv⟩ := e.decrease u
  have hv' := hv.differentiableAt
  have hn : m.zeta u ≠ 0 := e.nz u
  simp only [scale,Profile.Z]
  constructor
  · have : 0 < q^2 := zero_lt_one.trans hq
    positivity
  unfold scale
  simp only [Profile.Z]
  fun_prop (disch := positivity)

theorem transverse {u : ℝ} (hu : event (m.state u)) :
    ∃ d ≠ 0, HasDerivAt (fun t => (Tides.S (m.state t)).im) d u := by
  obtain ⟨ha,hb⟩ := e.coefficient u
  obtain ⟨d,hd,he⟩ := e.decrease u
  have hf := (hb.hasDerivAt.mul (he.const_sub (q^2))).mul (he.sub_const 1)
  have hg : (fun t => (Tides.S (m.state t)).im) =
      (fun t => scale m q a b t*(q^2-side m a b t)*(side m a b t-1)) :=
    funext e.factor
  rw [hg]
  refine ⟨_,?_,hf⟩
  have ht := Cuts.classify_pulse e.positive (e.gaps.1.trans e.gaps.2) e.sum (e.norm u) (e.nz u)
  have hn := (one_lt_pow₀ e.ordered (by decide : 2 ≠ 0)).ne'
  change _ + scale m q a b u*(q^2-side m a b u)*d ≠ 0
  rcases hu with h|h
  · have hs : side m a b u = q^2 :=
      (ht.1.mp (by rw [← e.S_eq]; exact h)).trans e.ratio
    simp [hs,ha,hd.ne,sub_eq_zero,hn]
  have hs : side m a b u = 1 := ht.2.1.mp (by rw [← e.S_eq]; exact h)
  simp [hs,ha,hd.ne,sub_eq_zero,hn]

end Transition

end
end Tidal.Taub
