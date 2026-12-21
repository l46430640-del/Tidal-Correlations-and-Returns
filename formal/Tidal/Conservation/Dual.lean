import Tidal.Conservation.Current
import Tidal.Conservation.Circulation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

theorem dual : Primitive (momentum s) (current s) (χ s) :=
  primitive_of (momentum_smooth s).smooth (current_smooth s).smooth (closed s)

def charge := ∫ x in (0:ℝ)..s.P, momentum s (0,x)

theorem charge_at (t : ℝ) :
    (∫ x in (0:ℝ)..s.P, (s.g.record t).p .M x) = charge s := by
  have he : (s.g.record t).p .M = fun x => momentum s (t,x) :=
    funext fun x => (momentum_eq s (t,x)).symm
  rw [he]
  exact circulation (dual s) (momentum_smooth s).smooth (current_smooth s) t

theorem shift (t x : ℝ) : χ s (t,x+s.P) = χ s (t,x)+charge s :=
  sub_eq_iff_eq_add'.mp (monodromy (dual s) (momentum_smooth s) (current_smooth s) t x)

/-- This obstruction applies to every primitive, independently of its additive constant. -/
theorem single_valued (h : Primitive (momentum s) (current s) W) :
    Smooth s.P W ↔ charge s = 0 :=
  periodic_iff h (momentum_smooth s) (current_smooth s)

theorem swap :
    ang (χ s) p = s.g.density p / factor s.g.f p ^ 2 * rad s.g.q p ∧
    rad (χ s) p = Y s p ^ 2 / s.g.density p * ang s.g.q p := by
  have ht : rad s.g.q p = flux s.g.f s.g.v p :=
    (value s.solution.second.smooth.contDiffAt).unique (s.solution.potential p)
  have hd : rad (χ s) p = current s p :=
    (value (dual s).smooth.contDiffAt).unique ((dual s).time p)
  have hn := s.g.pos p
  have hy := Ypos s p
  have hr : 0 < exp (-p.1) := exp_pos _
  have hf : factor s.g.f p = exp (-p.1)/Y s p :=
    (eq_div_iff hy.ne').mpr (potential_scale s p)
  rw [(dual s).space,hd,ht,s.solution.shear,flux,momentum,current,hf,← s.g.light]
  constructor <;> field_simp

end
end Tidal.Conservation
