import Tidal.Conservation.Square

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

theorem nonnegative : 0 ≤ loss s p :=
  mul_nonneg (half_pos (s.g.pos p)).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem decay : Antitone (total s s.energy) := by
  refine antitone_of_deriv_nonpos (fun t => (derivative s t).differentiableAt) fun t => ?_
  rw [(derivative s t).deriv,neg_nonpos]
  exact intervalIntegral.integral_nonneg s.period.le (fun _ _ => nonnegative s _)

theorem rate (t : ℝ) :
    (exp (-t)*charge s)^2/(2*total s (lever s) t) ≤ -deriv (total s s.energy) t := by
  rw [identity]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg s.period.le fun _ _ => ?_)
  exact mul_nonneg (half_pos (s.g.pos _)).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem strict (h : charge s ≠ 0) : StrictAnti (total s s.energy) := by
  apply strictAnti_of_deriv_neg
  intro t
  have hp := lever_pos s t
  exact neg_pos.mp ((show 0 < (exp (-t)*charge s)^2/(2*total s (lever s) t) by
    positivity).trans_le (rate s t))

theorem loss_loop (t : ℝ) : Function.Periodic (fun x => loss s (t,x)) s.P := by
  intro x
  have he : s.g.v (t,x+s.P) = s.g.v (t,x) := s.solution.driven.period t x
  simp only [loss,World.density,World.ell,l,y,u,he]

theorem equality (hd : deriv (total s s.energy) t = 0) (x : ℝ) :
    u s.g.v (t,x) = 0 ∧ y s.g.v (t,x) = 0 := by
  have hi := (loss_loop s t).intervalIntegral_add_eq 0 x
  rw [zero_add] at hi
  rw [(derivative s t).deriv,neg_eq_zero,total,hi] at hd
  have hl : loss s (t,x) = 0 := by
    by_contra hh
    have hx := lt_add_of_pos_right x s.period
    apply (intervalIntegral.integral_pos hx (cut_cont (smooth_loss s) t).continuousOn
      (fun z _ => nonnegative s _) ⟨x,left_mem_Icc.mpr hx.le,lt_of_le_of_ne (nonnegative s _) (Ne.symm hh)⟩).ne'
    exact hd
  have h := (mul_eq_zero.mp hl).resolve_left (half_pos (s.g.pos _)).ne'
  change u s.g.v (t,x)^2 + y s.g.v (t,x)^2 = 0 at h
  constructor <;> nlinarith only [h,sq_nonneg (u s.g.v (t,x)),sq_nonneg (y s.g.v (t,x))]

end
end Tidal.Conservation
