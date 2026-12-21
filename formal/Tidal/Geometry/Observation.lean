import Tidal.Geometry.Expansion

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

open Axis

/-- The electric and magnetic contractions of the spacetime Riemann
tensor, bundled in a single matrix, in square lapse units. -/
def normalWeyl : Tides.Mat := Matrix.of fun i j =>
  (⟨s.riemann p (space i) O O (space j),-s.riemann p (plus i) (minus i) O (space j)⟩ : ℂ)

def physical : Tides.Mat := ((s.N p:ℂ)^2)⁻¹ • s.normalWeyl p
def tidal : Tides.Mat := ((s.theta p:ℂ)^2)⁻¹ • s.physical p
def scalar := Matrix.trace (s.physical p ^ 2)
def index := Tides.special (s.physical p)

theorem measured : s.normalWeyl p = Matrix.of (Weyl (s.jet p)) := by
  ext i j
  simp only [normalWeyl,Matrix.of_apply,s.riemann_eq]
  rfl

theorem tidal_eq : s.tidal p = Endpoint.tidal (Island.reading s.g p.1 p.2) := by
  have hn : (s.N p:ℂ) ≠ 0 := by exact_mod_cast (s.Npos p).ne'
  rw [tidal,physical,s.measured,(Endpoint.actual _).2,← s.sum_reading,← s.reading,smul_smul]
  congr 1
  rw [theta,Complex.ofReal_div,← mul_inv,← mul_pow,div_mul_cancel₀ _ hn]

theorem norm_eq : ((s.theta p:ℂ)^2) • s.tidal p = s.physical p := by
  have ht : (s.theta p:ℂ) ≠ 0 := by exact_mod_cast (s.positive_expansion p).ne'
  rw [tidal,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 ht),one_smul]

theorem scalar_eq : s.scalar p = (s.theta p:ℂ)^4*Matrix.trace (s.tidal p ^ 2) := by
  rw [scalar,← s.norm_eq p,smul_pow,Matrix.trace_smul,smul_eq_mul,← pow_mul]


theorem index_eq : s.index p = Endpoint.index (Island.reading s.g p.1 p.2) := by
  have ht : (s.theta p:ℂ) ≠ 0 := by exact_mod_cast (s.positive_expansion p).ne'
  rw [index,← s.norm_eq p,Tides.units (pow_ne_zero _ ht),s.tidal_eq,Endpoint.index]

end Model

end
end Tidal.Geometry
