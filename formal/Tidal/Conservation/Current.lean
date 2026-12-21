import Tidal.Conservation.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

def Y := exp (s.g.f p)
def momentum := Y s p * u s.g.v p / a s.g.v p
def current := Y s p * z s.g.v p
def χ := potential (momentum s) (current s)

theorem Ypos : 0 < Y s p := exp_pos _

theorem light : s.g.density p * a s.g.v p = exp (-p.1) := by
  rw [← s.g.light,mul_div_cancel₀ _ (s.g.pos p).ne']

theorem potential_scale : factor s.g.f p * Y s p = exp (-p.1) := by
  rw [factor,Y,← exp_add]
  congr 1
  ring

theorem momentum_eq : momentum s p = (s.g.record p.1).p .M p.2 := by
  change _ = s.g.density p*exp (p.1+s.g.f p)*u s.g.v p
  rw [momentum,Y,exp_add,← s.g.light,exp_neg]
  have := s.g.pos p
  field_simp

theorem TY : Along p T (Y s) (Y s p*w s.g.v p) := (s.solution.height p).exp

theorem XY : Along p AreaWave.X (Y s) (Y s p*(y s.g.v p/a s.g.v p)) :=
  ((value s.solution.first.smooth.contDiffAt).eq (s.solution.tilt p)).exp

theorem momentum_smooth : Smooth s.P (momentum s) := by
  have h := s.solution.driven
  refine ⟨(s.solution.first.smooth.exp.mul (sm_u h).smooth).div
    (sm_a h) (fun p => (a_pos _ _).ne'),fun t x => ?_⟩
  have hp : s.g.f (t,x+s.P) = s.g.f (t,x) := s.solution.first.loop t x
  have hv : s.g.v (t,x+s.P) = s.g.v (t,x) := h.period t x
  simp only [cut,momentum,Y,a,l,u,hp,hv]

theorem current_smooth : Smooth s.P (current s) := by
  refine ⟨s.solution.first.smooth.exp.mul (sm_z s.solution.driven),fun t x => ?_⟩
  have hp : s.g.f (t,x+s.P) = s.g.f (t,x) := s.solution.first.loop t x
  have hv : s.g.v (t,x+s.P) = s.g.v (t,x) := s.solution.driven.period t x
  simp only [cut,current,Y,z,hp,hv]

theorem closed : Along p T (momentum s) (ang (current s) p) := by
  have h := s.solution.driven
  have hx : ang (current s) p = _ := (value (q := AreaWave.X)
    (current_smooth s).smooth.contDiffAt).unique
    ((XY s p).mul (value (sm_z h).contDiffAt))
  apply ((((TY s p).mul (s.Tu p)).div (Ta h p) (a_pos ..).ne')).eq
  rw [hx,s.drive]
  have := a_pos s.g.v p
  unfold Model.Xd ang AreaWave.X
  field_simp
  ring

end
end Tidal.Conservation
