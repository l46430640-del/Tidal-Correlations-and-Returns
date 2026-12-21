import Tidal.Conservation.Wave

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

theorem mixed_q :
    Along p T (ang s.g.q) (ang (flux s.g.f s.g.v) p) :=
  mix s.solution.second.smooth.contDiffAt (.of_forall s.solution.potential)
      (value (flux_smooth s.solution.driven s.solution.first).smooth.contDiffAt)

theorem dual_flux :
    coefficient s p*ang (χ s) p/Y s p^2 = flux s.g.f s.g.v p := by
  have hy := Ypos s p
  have ha := a_pos s.g.v p
  have he := potential_scale s p
  rw [transverse,(dual s).space,momentum,flux,(eq_div_iff hy.ne').mpr he,← light s p]
  field_simp

theorem dual_density :
    s.g.density p*rad (χ s) p/Y s p^2 = ang s.g.q p := by
  have := s.g.pos p
  have := Ypos s p
  rw [(swap s p).2]
  field_simp

theorem wave_χ :
    Along p T (fun q => s.g.density q*rad (χ s) q/Y s q^2)
      (ang (fun q => coefficient s q*ang (χ s) q/Y s q^2) p) := by
  simp only [dual_density,dual_flux]
  exact mixed_q s p

theorem orthogonal :
    2*ang s.g.twist p =
      -(rad s.g.f p * ang s.g.f p+rad (χ s) p * ang (χ s) p/Y s p^2) := by
  have ha := a_pos s.g.v p
  have hy := Ypos s p
  have hd : s.Xd p s.g.twist =
      -(w s.g.v p*y s.g.v p+u s.g.v p*z s.g.v p)/2 := by
    apply mul_left_cancel₀ (s.Dpos p).ne'
    rw [mul_comm (s.D p) (-(w _ _ * _ + _) / 2)]
    exact ((s.lateral p s.solution.sm_d).exp).unique (s.XD p)
  rw [Model.Xd] at hd
  have hh := (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans hd)
  rw [hh,(dual s).space,height,s.solution.tilt,velocity,momentum,current]
  field_simp

end
end Tidal.Conservation
