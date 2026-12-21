import Tidal.Geometry.Intrinsic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

open Axis

theorem equations : Frame.Equations (s.jet p) := Vacuum.equations ..

theorem gauss (i j : Fin 3) :
    (s.normalWeyl p i j).re =
      s.ricci3 p i j+s.sum p*s.shape p i j-s.shape2 p i j := by
  have he : (s.normalWeyl p i j).re = (Frame.E (s.rates p) (s.jet p).b).entry i j := by
    rw [s.measured]
    exact (s.equations p).electric i j
  rw [he,s.sum_eq]
  simp only [ricci3,s.induced_eq,shape2,s.shape_eq,s.connection_eq]
  fin_cases i <;> fin_cases j <;>
    simp [spatialSum,Frame.E,Frame.Sym.entry,space,derivative,gamma,bracket,tr] <;> ring

theorem codazzi (i j : Fin 3) : (s.normalWeyl p i j).im = s.curl p i j := by
  simp only [normalWeyl,Matrix.of_apply,riemann,curl,nabla,s.connection_eq,s.bracket_eq]
  fin_cases i <;> fin_cases j <;>
    simp [plus,minus,space,contract,spatialSum,gamma,bracket] <;> ring

theorem momentum (j : Fin 3) :
    spatialSum (fun a => s.nabla p a a (space j)) =
      spatialSum (fun a => s.nabla p (space j) a a) := by
  have he := (s.equations p).toConstraints
  change Constraints (s.rates p) (s.jet p).b at he
  fin_cases j <;>
    simp [spatialSum,nabla,s.grad_eq,s.connection_eq,space,derivative,gamma,tr,
      he.density,he.twist]
  linarith only [he.momentum]


end Model

end
end Tidal.Geometry
