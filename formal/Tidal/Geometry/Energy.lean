import Tidal.Geometry.Rows

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

theorem density_rate :
    Along p T s.g.density (-(s.D p^2/2)*s.g.density p) :=
  (s.logarithms p).1.exp.eq (mul_comm ..)

theorem lapse_rate :
    Along p T (fun q => s.g.density q*s.N q) (-tr (s.rates p)*(s.g.density p*s.N p)) := by
  apply ((s.density_rate p).mul (s.TN p)).eq
  ring

theorem expansion_clock :
    Along p T (fun q => log (s.g.density q*s.N q)) (-tr (s.rates p)) := by
  have hp := mul_pos (s.g.pos p) (s.Npos p)
  have h := HasDerivAt.log (s.lapse_rate p) (by rw [line_zero]; exact hp.ne')
  apply h.congr_deriv
  simp only [line_zero,mul_div_cancel_right₀ _ hp.ne']

def energy := s.g.density p*(s.rates p).H

theorem balance :
    Along p T s.energy
      (R p/2*ang (J s.g.v) p - s.g.density p/2*(u s.g.v p^2+y s.g.v p^2)) := by
  have h := s.solution.driven
  have hw := (sm_w h).smooth
  have hu := (sm_u h).smooth
  have hy := sm_y h
  have hz := sm_z h
  have hx := (s.lateral p (f := J s.g.v) ((hw.mul hy).add (hu.mul hz))).unique
    (((s.lateral p hw).mul (s.lateral p hy)).add ((s.lateral p hu).mul (s.lateral p hz)))
  have he := (Along.const p T 1).add
    ((((((s.Tw p).sq.add (s.Tu p).sq).add (s.Ty p).sq).add
      (s.Tz p).sq).add (s.TD p).sq).divConst 4)
  apply ((s.density_rate p).mul he).eq
  have hn : R p = a s.g.v p*s.g.density p := by
    rw [R,← s.g.light,div_mul_cancel₀ _ (s.g.pos p).ne']
  rw [hn]
  unfold Xd at hx ⊢
  linear_combination -s.g.density p/2*hx


end Model

end
end Tidal.Geometry
