import Tidal.Geometry.Evolution

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

open Vacuum (variation form)

/-- Derivatives of the 64 connection coefficients follow from five
directional derivatives. The subtraction of c removes the lapse factor. -/
theorem gamma_slope {v : Point} {W U Y Z L : ℝ}
    (hw : Along p v (w s.g.v) W) (hu : Along p v (u s.g.v) U)
    (hy : Along p v (y s.g.v) Y) (hz : Along p v (z s.g.v) Z) (hd : Along p v s.D L)
    (c : ℝ) (i j k : Axis) :
    Along p v (fun q => gamma (s.rates q) i j k)
      (gamma (variation (s.rates p) W U Y Z L c) i j k+c*gamma (s.rates p) i j k) := by
  have h₀ := Along.const p v 0
  have hn := Along.const p v 1
  have h₁ := hw.divConst 2
  have h₂ := hu.divConst 2
  have h₃ := hy.divConst 2
  have h₄ := hz.divConst 2
  have h₅ := hd.divConst 2
  have ht := hn.sub ((hn.add
      (((((hw.sq.add hu.sq).add hy.sq).add hz.sq).add hd.sq).divConst 4)).add h₁)
  have ha := ((((hw.mul hy).add (hu.mul hz)).add hy).neg).divConst 2
  cases i <;> cases j <;> cases k <;> simp only [gamma,tr,variation,rates,form] <;>
    first | apply h₀.eq | apply h₁.eq | apply h₂.eq | apply h₃.eq | apply h₄.eq |
      apply h₅.eq | apply ha.eq | apply h₂.neg.eq | apply h₃.neg.eq | apply h₄.neg.eq |
      apply h₅.neg.eq | apply (hn.add h₁).neg.eq | apply ht.eq
  all_goals ring

theorem time_slope (i j k : Axis) :
    Along p T (fun q => gamma (s.rates q) i j k)
      (gamma (s.jet p).t i j k + (s.D p^2/2-tr (s.rates p))*gamma (s.rates p) i j k) :=
  s.gamma_slope p (s.Tw p) (s.Tu p) (s.Ty p) (s.Tz p) (s.TD p) _ i j k

theorem side_slope (i j k : Axis) :
    Along p (s.transverse p) (fun q => gamma (s.rates q) i j k)
      (gamma (s.jet p).b i j k + (s.rates p).a*gamma (s.rates p) i j k) :=
  s.gamma_slope p (s.lateral p (sm_w s.solution.driven).smooth)
    (s.lateral p (sm_u s.solution.driven).smooth)
    (s.lateral p (sm_y s.solution.driven)) (s.lateral p (sm_z s.solution.driven))
    (s.XD p) _ i j k


end Model

end
end Tidal.Geometry
