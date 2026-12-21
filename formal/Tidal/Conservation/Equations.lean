import Tidal.Conservation.Exchange

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable (s : Model) (p : Point)

theorem shear_rate : flux s.g.f s.g.v p =
    factor s.g.f p^2*momentum s p/s.g.density p := by
  have hr : rad s.g.q p = flux s.g.f s.g.v p :=
    (value s.solution.second.smooth.contDiffAt).unique (s.solution.potential p)
  rw [← hr,← (dual s).space,(swap s p).1]
  have := s.g.pos p
  have : 0 < factor s.g.f p := exp_pos _
  field_simp

/-- Divergence form in the original polarization variables. -/
theorem polarizations :
    Along p T (fun q => s.g.density q * w s.g.v q)
      (ang (fun q => coefficient s q * ang s.g.f q) p +
        s.g.density p*(u s.g.v p^2-z s.g.v p^2)) ∧
    Along p T s.g.q (factor s.g.f p^2*momentum s p/s.g.density p) ∧
    Along p T (momentum s) (ang (fun q => Y s q^2*ang s.g.q q/s.g.density q) p) ∧
    Along p T (ang s.g.q)
      (ang (fun q => factor s.g.f q^2*momentum s q/s.g.density q) p) := by
  have hw := wave_f s p
  simp only [height,stress] at hw
  have hq := s.solution.potential p
  rw [shear_rate s p] at hq
  have he := mixed_q s p
  have hf : flux s.g.f s.g.v = fun q => factor s.g.f q^2*momentum s q/s.g.density q :=
    funext (shear_rate s)
  rw [hf] at he
  refine ⟨hw,hq,?_,he⟩
  have ha : current s = fun q => Y s q^2*ang s.g.q q/s.g.density q := by
    funext q
    rw [← velocity,(swap s q).2,div_mul_eq_mul_div]
  rw [← ha]
  exact closed s p

end
end Tidal.Conservation
