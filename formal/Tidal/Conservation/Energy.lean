import Tidal.Conservation.Dual

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

def loss := s.g.density p/2*(u s.g.v p^2+y s.g.v p^2)
def lever := s.g.density p * Y s p^2

def total (s : Model) (F : Scalar) (t : ℝ) := ∫ x in (0:ℝ)..s.P, F (t,x)

theorem smooth_J : Smooth s.P (J s.g.v) := by
  have h := s.solution.driven
  refine ⟨((sm_w h).smooth.mul (sm_y h)).add ((sm_u h).smooth.mul (sm_z h)),fun t x => ?_⟩
  have he : s.g.v (t,x+s.P) = s.g.v (t,x) := h.period t x
  simp only [cut,J,w,y,u,z,he]

theorem smooth_energy : ContDiff ℝ ∞ s.energy := by
  have h := s.solution.driven
  have hD : ContDiff ℝ ∞ s.D := s.solution.sm_d.exp
  exact s.solution.sm_n.mul (contDiff_const.add
    (((((((sm_w h).smooth.pow 2).add ((sm_u h).smooth.pow 2)).add
      ((sm_y h).pow 2)).add ((sm_z h).pow 2)).add (hD.pow 2)).div_const 4))

theorem smooth_loss : ContDiff ℝ ∞ (loss s) :=
  (s.solution.sm_n.div_const 2).mul
    (((sm_u s.solution.driven).smooth.pow 2).add ((sm_y s.solution.driven).pow 2))

theorem smooth_lever : ContDiff ℝ ∞ (lever s) :=
  s.solution.sm_n.mul (s.solution.first.smooth.exp.pow 2)

theorem cut_cont (hf : ContDiff ℝ ∞ F) (t : ℝ) : Continuous (fun x => F (t,x)) :=
  hf.continuous.comp (continuous_const.prodMk continuous_id)

theorem spatial_zero (hf : Smooth P F) (t : ℝ) :
    (∫ x in (0:ℝ)..P, ang F (t,x)) = 0 := by
  have ha : ContDiff ℝ ∞ (ang F) := diff_smooth hf.smooth _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => F (t,x))
    (fun x _ => angular (hf.smooth.differentiable (by simp) (t,x)))
    ((cut_cont ha t).intervalIntegrable ..)]
  exact sub_eq_zero.mpr (by simpa only [cut,zero_add] using hf.loop t 0)

theorem derivative (t : ℝ) :
    HasDerivAt (total s s.energy) (-total s (loss s) t) t := by
  have hj : ContDiff ℝ ∞ (ang (J s.g.v)) := diff_smooth (smooth_J s).smooth _
  have hg : Continuous (fun p : Point =>
      Model.R p/2*ang (J s.g.v) p-loss s p) :=
    ((continuous_fst.neg.rexp.div_const 2).mul hj.continuous).sub (smooth_loss s).continuous
  apply (AreaWave.parameter (F := s.energy) (G := fun p =>
    Model.R p/2*ang (J s.g.v) p-loss s p) isOpen_univ (mem_univ t) (c := 0) (d := s.P)
    (fun r _ => cut_cont (smooth_energy s) r) (fun _ _ => hg.continuousAt)
    (fun r _ => at_time (smooth_energy s).contDiffAt (s.balance r))).congr_deriv
  simp only [Model.R]
  rw [intervalIntegral.integral_sub (f := fun x => exp (-t)/2 * ang (J s.g.v) (t,x))
    ((continuous_const.mul (cut_cont hj t)).intervalIntegrable ..)
    ((cut_cont (smooth_loss s) t).intervalIntegrable ..),intervalIntegral.integral_const_mul,
    spatial_zero (smooth_J s),mul_zero,zero_sub]
  rfl

end
end Tidal.Conservation
