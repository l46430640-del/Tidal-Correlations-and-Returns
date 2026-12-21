import Tidal.Conservation.Energy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

def residual (s : Model) (k : ℝ) (p : Point) := s.g.density p/2*
  ((u s.g.v p-k*Y s p)^2+y s.g.v p^2)

theorem square (k : ℝ) :
    residual s k p =
    (loss s p + k^2/2*lever s p) - (k * exp (-p.1))*momentum s p := by
  rw [residual,loss,lever,momentum,← light s p]
  have := a_pos s.g.v p
  field_simp
  ring

theorem lever_pos (t : ℝ) : 0 < total s (lever s) t := by
  have hp (x : ℝ) : 0 < lever s (t,x) := mul_pos (s.g.pos _) (sq_pos_of_pos (Ypos s _))
  apply intervalIntegral.integral_pos s.period (cut_cont (smooth_lever s) t).continuousOn
    (fun x _ => (hp x).le)
  exact ⟨0,left_mem_Icc.mpr s.period.le,hp 0⟩

theorem averaging (t k : ℝ) :
    total s (residual s k) t =
      total s (loss s) t + k^2/2*total s (lever s) t - k*exp (-t)*charge s := by
  have hu := (cut_cont (smooth_loss s) t).intervalIntegrable (μ := volume) 0 s.P
  have hv := ((cut_cont (smooth_lever s) t).intervalIntegrable (μ := volume) 0 s.P).const_mul (k^2/2)
  have hw := ((cut_cont (momentum_smooth s).smooth t).intervalIntegrable
    (μ := volume) 0 s.P).const_mul (k*exp (-t))
  simp only [total,square]
  rw [intervalIntegral.integral_sub (hu.add hv) hw,intervalIntegral.integral_add hu hv,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    circulation (dual s) (momentum_smooth s).smooth (current_smooth s)]
  rfl

def center (s : Model) (t : ℝ) := exp (-t)*charge s/total s (lever s) t

theorem identity (t : ℝ) :
    -deriv (total s s.energy) t =
      (exp (-t)*charge s)^2/(2*total s (lever s) t) +
        total s (residual s (center s t)) t := by
  rw [(derivative s t).deriv,neg_neg,averaging,center]
  have := lever_pos s t
  field_simp
  ring

end
end Tidal.Conservation
