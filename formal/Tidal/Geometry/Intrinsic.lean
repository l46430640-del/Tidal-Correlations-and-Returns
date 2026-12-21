import Tidal.Geometry.Observation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

open Axis

def spatialSum (f : Axis → ℝ) := f Axis.X+f Y+f B

/-- Curvature of the induced connection. Restrict each contraction
to spatial indices and use the tangential connection derivatives. -/
def induced (i j k l : Axis) :=
  let Γ := s.connection p
  s.grad p i j k l - s.grad p j i k l + spatialSum fun m =>
    Γ j k m * Γ i m l - Γ i k m * Γ j m l - s.comm p i j m * Γ m k l

def ricci3 (i j : Fin 3) :=
  spatialSum fun m => s.induced p m (space i) (space j) m

def scal3 := s.ricci3 p 0 0+s.ricci3 p 1 1+s.ricci3 p 2 2

def curved := -s.scal3 p / (s.sum p)^2

def shape2 (i j : Fin 3) :=
  s.shape p i 0*s.shape p 0 j+s.shape p i 1*s.shape p 1 j+s.shape p i 2*s.shape p 2 j

/-- Spatial covariant derivative of the expansion in units N². -/
def nabla (a i j : Axis) :=
  let Γ := s.connection p
  (-s.grad p a i O j) + spatialSum fun m => Γ a i m * Γ m O j + Γ a j m * Γ i O m

def curl (i j : Fin 3) :=
  s.nabla p (plus i) (minus i) (space j) - s.nabla p (minus i) (plus i) (space j)

theorem induced_eq (i j k l : Axis) :
    s.induced p i j k l =
    derivative (s.jet p) i j k l - derivative (s.jet p) j i k l + spatialSum fun m =>
      gamma (s.rates p) j k m * gamma (s.rates p) i m l -
      gamma (s.rates p) i k m * gamma (s.rates p) j m l -
      bracket (s.rates p) i j m * gamma (s.rates p) m k l := by
  simp only [induced,s.grad_eq,s.connection_eq,s.bracket_eq]

theorem scalar_curvature : s.scal3 p = -(y s.g.v p^2+z s.g.v p^2)/2 := by
  simp [scal3,ricci3,s.induced_eq,spatialSum,space,derivative,gamma,bracket]
  simp only [rates,Vacuum.form]
  ring

theorem curvature_fraction :
    s.curved p = (y s.g.v p^2+z s.g.v p^2)/(2*(s.sum p)^2) := by
  rw [curved,s.scalar_curvature,div_mul_eq_div_div]
  ring

theorem hamiltonian :
    s.scal3 p + (s.sum p)^2 =
      s.shape2 p 0 0+s.shape2 p 1 1+s.shape2 p 2 2 := by
  rw [s.scalar_curvature,s.sum_eq]
  simp [shape2,s.shape_eq,s.connection_eq,space,gamma,tr,rates,Vacuum.form]
  ring

theorem fraction :
    s.curved p = 1 - Matrix.trace (s.pi p ^ 2) := by
  have h := s.sum_pos p
  rw [curved,pi,smul_pow,Matrix.trace_smul,smul_eq_mul,inv_pow,sq (Matrix.of _)]
  have ht : Matrix.trace (Matrix.of (s.shape p) * Matrix.of (s.shape p)) =
      s.shape2 p 0 0+s.shape2 p 1 1+s.shape2 p 2 2 := by
    simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_succ,shape2,add_assoc]
  rw [ht,← s.hamiltonian]
  field_simp
  ring


end Model

end
end Tidal.Geometry
