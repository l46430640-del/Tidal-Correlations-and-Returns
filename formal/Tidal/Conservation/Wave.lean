import Tidal.Conservation.Dual

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

theorem height : rad s.g.f p = w s.g.v p :=
  (value s.solution.first.smooth.contDiffAt).unique (s.solution.height p)

theorem velocity : rad (χ s) p = current s p :=
  (value (dual s).smooth.contDiffAt).unique ((dual s).time p)

def coefficient := exp (-p.1)^2 / s.g.density p

theorem transverse : coefficient s p = s.g.density p*a s.g.v p^2 := by
  rw [coefficient,← light s p]
  have := s.g.pos p
  field_simp

theorem horizontal :
    coefficient s p * ang s.g.f p = exp (-p.1)*y s.g.v p := by
  rw [transverse,s.solution.tilt,← light s p]
  have := a_pos s.g.v p
  field_simp

theorem stress :
    (coefficient s p*ang (χ s) p^2-s.g.density p*rad (χ s) p^2)/Y s p^2 =
      s.g.density p*(u s.g.v p^2-z s.g.v p^2) := by
  rw [(dual s).space,velocity,transverse,current,momentum]
  have := a_pos s.g.v p
  have := Ypos s p
  field_simp

theorem wave_f :
    Along p T (fun q => s.g.density q * rad s.g.f q)
      (ang (fun q => coefficient s q * ang s.g.f q) p +
        (coefficient s p*ang (χ s) p^2-s.g.density p*rad (χ s) p^2)/Y s p^2) := by
  simp only [height,horizontal,stress]
  have h := s.solution.driven
  have hx : ang (fun q => exp (-q.1)*y s.g.v q) p = _ :=
    (value (p := p) (q := AreaWave.X) (contDiff_fst.neg.exp.mul (sm_y h)).contDiffAt).unique
      (((Along.radius p AreaWave.X).neg.exp).mul (value (sm_y h).contDiffAt))
  apply ((s.density_rate p).mul (s.Tw p)).eq
  rw [hx,Model.Xd,← light s p]
  simp only [AreaWave.X,neg_zero,mul_zero,zero_mul,zero_add,ang]
  ring

end
end Tidal.Conservation
