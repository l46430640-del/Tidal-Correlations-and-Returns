import Tidal.Data.Slice

open Set Filter Topology Real
namespace Tidal.Data
noncomputable section
open Turn Flux

/-! Only a bound on H / |p| at a zero enters the pulse estimates.
The absolute lower bound for n is used in the proper clock and the
inverse problem for geodesics. All constants are allowed to vary. -/

structure Ratios (C : ℝ) (x : State) : Prop where
  velocity : State.h x ≤ 32*C*log (x 0)^3*speed x
  side : tanh (x 0/(2*log (x 0)^2))*gap x ≤ |State.h x-2*State.n x|

structure Control (C : ℝ) (x : State) : Prop where
  time : 1 < x 0
  density : Flux.lower (x 0) ≤ (1+|C|)*State.n x
  energy : State.h x ≤ 4*C/x 0
  twist : |x 4| ≤ 8*C*x 0*log (x 0)^3
  crossing : x 1 = 0 → Ratios C x

variable {x : State} {C : ℝ}

theorem ratio_bound {v : ℝ} (ht : 1 < x 0) (hh : State.h x ≤ 4*C/x 0)
    (hv : Flux.lower (x 0) ≤ v) : State.h x ≤ 32*C*log (x 0)^3*v := by
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  have hc : 0 < C := by
    linarith only [(le_div_iff₀ hp).mp hh,mul_pos (State.hpos x) hp]
  apply hh.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity))
  unfold Flux.lower
  field_simp
  norm_num

theorem control (h : Rough C x) : Control C x := by
  refine ⟨h.time,h.density.trans (le_mul_of_one_le_left (exp_pos _).le
    (by linarith [abs_nonneg C])),h.energy,h.twist,fun hz => ?_⟩
  have hu := h.crossing hz
  exact ⟨ratio_bound h.time h.energy hu.velocity,hu.side⟩

end
end Tidal.Data
