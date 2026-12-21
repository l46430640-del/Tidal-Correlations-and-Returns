import Tidal.FreeFall.Proper
import Tidal.Geometry.Curvature

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis
variable {α : ℝ → ℝ} {v : Velocity}

def direction (s : Model) (p : Point) (v : Velocity) : Frame.Vector :=
  let w := s.N p/v.G
  let b := AreaWave.a s.g.v p*(v.b/v.G)
  ⟨1,w*(v.x/s.U p-s.g.q p*v.y/s.V p)-s.G p*b,w*v.y/s.V p-s.H p*b,b⟩

theorem frame (s : Model) (p : Point) (hv : v.unit) (i : Axis) :
    s.eval p (direction s p v) i = s.N p/v.G*v.atAxis i := by
  have hg := hv.1
  have hu := s.Upos p
  have hv' := s.Vpos p
  have hb := s.Bpos p
  cases i <;> simp only [Model.eval,direction,Velocity.atAxis,← s.light p] <;>
    field_simp <;> ring

theorem length (s : Model) (p : Point) (hv : v.unit) :
    let w := direction s p v
    s.metric p w w = -(s.N p/v.G)^2 := by
  simp only [Model.metric,Frame.inner,frame s p hv,Velocity.atAxis]
  linear_combination -(s.N p/v.G)^2*hv.2

theorem covariant (h : Parallel s α u t) (i : Axis) :
    let p := (t,α t)
    let v := u t
    HasDerivAt (fun w => (u w).atAxis i)
      (rate s α u t * (-contract fun j => contract fun k =>
        s.connection p j k i/s.N p * v.atAxis j * v.atAxis k)) t := by
  let p := (t,α t)
  apply (h.2.2 i).congr_deriv
  have := s.Npos p
  have hg := h.1.1
  change acceleration (s.rates p) _ _ / _ = (s.N p/(u t).G) * (-contract _)
  simp only [acceleration,contract,s.connection_eq,div_mul_eq_mul_div,← add_div,p] at *
  field_simp

end
end Tidal.FreeFall
