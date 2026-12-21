import Tidal.Homogeneous.Kasner
import Tidal.Geometry.Energy
import Tidal.Geometry.Expansion
import Tidal.Replica.Proper

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

/-- The coefficient of logarithmic proper time. -/
def total (s : Model) := momentum s.g 0+2*energy s.g 0
def remain (s : Model) (t : ℝ) := 2*(density s.g t*s.N (t,0))/total s

theorem line {f : Scalar} {a : ℝ} (hd : Along (t,x) AreaWave.T f a) :
    HasDerivAt (fun u => f (u,x)) a t := by
  have he : HasDerivAt (fun z => f (t+z,x)) a 0 := by
    simpa only [Along, Weaver.line,AreaWave.T,mul_one,mul_zero,add_zero] using hd
  have hl := HasDerivAt.comp_sub_const t t (f := fun z => f (t+z,x)) (f' := a)
    (by simpa only [sub_self] using he)
  simpa only [add_sub_cancel] using hl

theorem total_eq (h : Branch s.P s.g) (t : ℝ) :
    total s = momentum s.g t+2*energy s.g t := by
  rw [total,h.p_eq 0 t,h.H_eq 0 t]

theorem total_pos (h : Branch s.P s.g) : 0 < total s := by
  have hp := h.p_pos 0
  unfold total
  linarith [strict s.g 0]

theorem remain_pos (h : Branch s.P s.g) (t : ℝ) : 0 < remain s t :=
  div_pos (mul_pos two_pos (mul_pos (positive ..) (s.Npos _))) (total_pos h)

theorem uniform (h : Branch s.P s.g) (t x : ℝ) :
    s.N (t,x) = s.N (t,0) ∧ s.V (t,x) = s.V (t,0) ∧ s.U (t,x) = s.U (t,0) ∧
      s.D (t,x) = s.D (t,0) ∧ s.g.density (t,x) = density s.g t := by
  simp only [Model.N,Model.V,Model.U,Model.D,Model.R,World.twist,World.density,World.ell,
    AreaWave.b,AreaWave.l,h.sheet,h.uniformF,density,and_self]

theorem volume_rate (h : Branch s.P s.g) (t x : ℝ) :
    2*density s.g t*s.sum (t,x) = total s := by
  rw [s.sum_reading,h.observation,total_eq h]
  exact Homogeneous.lapse ..

theorem derivative (h : Branch s.P s.g) (t x : ℝ) :
    HasDerivAt (remain s) (-s.N (t,x)) t := by
  apply (((line (s.lapse_rate (t,0))).const_mul 2).div_const (total s)).congr_deriv
  have he := volume_rate h t 0
  rw [← s.sum_eq, (uniform h t x).1,div_eq_iff (total_pos h).ne',← he]
  change 2 * (-_ * (density s.g t*_)) = _
  ring

theorem log_rate (h : Branch s.P s.g) (t : ℝ) :
    HasDerivAt (fun u => log (remain s u)) (-total s/(2*density s.g t)) t := by
  have := s.Npos (t,0)
  have := total_pos h
  have := positive s.g t
  apply ((derivative h t 0).log (remain_pos h t).ne').congr_deriv
  rw [remain]
  field_simp

theorem reciprocal (h : Branch s.P s.g) (t x : ℝ) :
    remain s t * s.theta (t,x) = 1 := by
  have hn := s.Npos (t,0)
  have ht := total_pos h
  have he := volume_rate h t x
  rw [remain,Model.theta,(uniform h t x).1]
  field_simp
  nlinarith

end
end Tidal.KasnerChart
