import Tidal.Focus.Rescale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

def base (s : Model) (A : ℝ) (hd : 0 < d) : Strip where
  N := field A d d (lapse s)
  C := field A d d (speed s)
  B := field A d 1 (width s)
  h := field A d d (normal s)
  a := field A d d (side s)
  pos _ := mul_pos hd (s.Npos _)
  width _ := mul_pos one_pos (s.Bpos _)
  scale z := by
    change 1*s.Bx (point A d z)*(d*a s.g.v (point A d z)) = d*s.N (point A d z)
    rw [← s.light,one_mul,mul_left_comm,mul_div_cancel₀ _ (s.Bpos _).ne']
  rate z := by
    rw [partial_t]
    have hh : rad (width s) (point A d z) = normal s (point A d z)*width s (point A d z) :=
      FreeFall.rad_eq (width s).smooth (s.TB _)
    rw [hh]
    change _ = d*normal s (point A d z)*(1*width s (point A d z))
    ring
  side z := by
    rw [partial_x]
    have hh : a s.g.v (point A d z)*ang (lapse s) (point A d z) =
        side s (point A d z)*s.N (point A d z) := FreeFall.ang_eq (lapse s).smooth (s.XN _)
    have hv := s.Npos (point A d z)
    have hb := s.Bpos (point A d z)
    change _ = d*side s (point A d z)*(1*s.Bx (point A d z))
    rw [← s.light] at hh
    field_simp at hh
    rw [one_mul,hh,mul_assoc,mul_comm (s.Bx _)]

theorem initial (s : Model) (hd : 0 < d) (A x : ℝ) :
    (base s A hd).mean d x = s.theta (A,x) := by
  change (d-d*(1-tr (s.rates (point A d (0,x)))))/(d*s.N (point A d (0,x))) = _
  simp only [point,mul_zero,add_zero,Model.theta,s.sum_eq]
  rw [show d-d*(1-tr (s.rates (A,x))) = d*tr (s.rates (A,x)) by ring,
    mul_div_mul_left _ _ hd.ne']

theorem lapse_rate (s : Model) (hd : 0 < d) (A : ℝ) (q : Point) :
    (base s A hd).N.dt q = field A d d (logRate s) q*(base s A hd).N q := by
  change (field A d d (lapse s)).dt q = d*logRate s (point A d q)*(d*lapse s (point A d q))
  rw [partial_t,show rad (lapse s) (point A d q) = logRate s (point A d q)*lapse s (point A d q)
    from FreeFall.rad_eq (lapse s).smooth (s.TN _)]
  ring

theorem periodic (s : Model) (hd : 0 < d) (A : ℝ) : (base s A hd).Period s.P := by
  refine ⟨s.period,?_,?_⟩
  all_goals
    intro t x
    have hv : s.g.v (A+d*t,x+s.P) = s.g.v (A+d*t,x) := s.solution.driven.period _ _
    have he : s.g.f (A+d*t,x+s.P) = s.g.f (A+d*t,x) := s.solution.first.loop _ _
    simp [base,field,point,speed,lapse,Model.N,Model.R,Model.D,Model.V,World.twist,
      a,l,AreaWave.b,hv,he]

end
end Tidal.Focus
