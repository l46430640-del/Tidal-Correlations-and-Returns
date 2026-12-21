import Tidal.Impulse.Costs

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f : ℝ → ℝ}
open Landing

theorem speed_eq (ht : o.a ≤ t) (g : Quadrature.World) (κ : ℝ) :
    cut (AreaWave.a g.v) (clock o κ t) =
      fun y => (radius o κ t/o.n t)*exp (-ld g o κ t y) := by
  funext y
  simp only [cut,AreaWave.a,radius,ld,Quadrature.World.ell,neg_sub,exp_sub,exp_log (o.npos ht)]
  have := o.npos ht
  field_simp

theorem push_eq (ht : o.a ≤ t) (g : Quadrature.World) (κ x : ℝ) (m : Charge) :
    (metric g m).push (clock o κ t,x) = exp (ld g o κ t x+2*dd g o κ t x)*m.twist⁻¹*
      shifted g m (clock o κ t,x)*(o.φ t/o.n t) := by
  rw [← density ht]
  simp only [metric,ld,dd,Quadrature.World.density,D,exp_add,exp_sub,mul_sub,
    exp_log (o.npos ht),two_mul,exp_add]
  have := o.npos ht
  field_simp


namespace Slip
variable (h : Slip g o κ c θ t x E) (hl : Limit o κ c M) (hm : Fixed m M)
include h

theorem factor : exp (-ld g o κ t x) ≤ exp 1 :=
  exp_le_exp.mpr ((neg_le_abs _).trans (h.l.value.trans h.unit))

theorem velocity (hδ : E ≤ log 2) :
    AreaWave.a g.v (clock o κ t,x) ≤ 2*(radius o κ t/o.n t) := by
  change cut (AreaWave.a g.v) (clock o κ t) x ≤ _
  rw [speed_eq h.active,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr ((neg_le_abs _).trans
    (h.l.value.trans hδ))).trans_eq (exp_log two_pos))
      (div_pos (radius_pos ..) (o.npos h.active)).le

include hl

theorem gradient (hg : Quadrature.Solution P g) :
    |Weaver.ang (AreaWave.a g.v) (clock o κ t,x)| ≤
      exp 1*(4*M^2)*(radius o κ t*o.h t) := by
  have hr := radius_pos o κ t
  have hn := o.npos h.active
  have hd := h.l.smooth.differentiableAt (by simp)
  have he := congrFun (slope (Quadrature.sm_a hg.driven) (clock o κ t)) x
  change |cut (Weaver.ang (AreaWave.a g.v)) (clock o κ t) x| ≤ _
  have hn' : HasDerivAt (fun u => -ld g o κ t u) (-deriv (ld g o κ t) x) x := hd.hasDerivAt.neg
  rw [← he,speed_eq h.active,
    ((hn'.exp).const_mul (radius o κ t/o.n t)).deriv,
    abs_mul,abs_of_pos (div_pos hr hn),abs_mul,abs_neg,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h.factor
    ((derivative h.l).trans (h.square.trans (hl.shift h.active))) (abs_nonneg _) (exp_pos _).le)
    (div_pos hr hn).le).trans_eq
  field_simp

include hm

theorem push :
    |(metric g m).push (clock o κ t,x)| ≤
      exp 3*M*liftK M*(o.φ t/o.n t) := by
  have hn := o.npos h.active
  have hp := o.φpos h.active
  have he := exp_le_exp.mpr (show ld g o κ t x+2*dd g o κ t x ≤ 3 by
    linarith only [(le_abs_self _).trans h.d.value,(le_abs_self _).trans h.l.value,h.unit])
  have hk := hm.twist
  have := hl.one
  rw [push_eq h.active,abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_pos (inv_pos.mpr hk),abs_of_pos (div_pos hp hn)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul he hm.scale (by positivity)
    (exp_pos _).le) (h.shift hl hm).size (abs_nonneg _) (by positivity)) (div_pos hp hn).le

end Slip

end
end Tidal.Impulse
