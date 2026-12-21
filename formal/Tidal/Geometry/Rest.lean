import Tidal.Geometry.Gauss
import Tidal.Gauge.Power

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

open Boost Gauge Tides
open scoped Matrix
variable {e : Axis → Four}

/-- Timelike tetrad measurement in the area frame, including orientation. -/
def rest (e : Axis → Four) := ((s.N p:ℂ)^2)⁻¹ • observed (s.jet p) e

theorem physical_eq :
    s.physical p = ((s.N p:ℂ)^2)⁻¹ • Matrix.of (W (s.jet p).u (s.jet p).b).entry := by
  rw [physical,s.measured]
  congr 1
  exact Matrix.ext (s.equations p).weyl

theorem symmetric : (s.physical p)ᵀ = s.physical p := by
  rw [s.physical_eq]
  ext i j : 1
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> rfl

theorem transform (he : Ortho e) :
    s.rest p e = (parity e).mapMatrix (timed e * s.physical p * (timed e)ᵀ) := by
  rw [rest,observed_eq he (s.equations p),s.physical_eq,Matrix.mul_smul,Matrix.smul_mul,
    Gauge.map_smul,map_inv₀,map_pow,fixes]

theorem trace_power (he : Ortho e) (k : ℕ) :
    Matrix.trace (s.rest p e ^ k) = parity e (Matrix.trace (s.physical p ^ k)) := by
  rw [s.transform p he,← map_pow,Gauge.trace,Gauge.rotate (Gauge.orthogonal he),
    Matrix.trace_mul_cycle,Gauge.orthogonal he,one_mul]

theorem observer (he : Ortho e) :
    special (s.rest p e) = parity e (s.index p) ∧
      Spectral.moduli (s.rest p e) = Spectral.moduli (s.physical p) := by
  constructor
  · simp only [special,index,s.trace_power p he,map_div₀,map_mul,map_pow,map_ofNat]
  rw [s.transform p he,moduli_map,moduli_rotate (Gauge.orthogonal he)]

theorem difference (he : Ortho e) :
    Optics.electric (s.rest p e)-Optics.magnetic (s.rest p e) = (s.scalar p).re := by
  have hs : (s.rest p e)ᵀ = s.rest p e := by
    rw [s.transform p he]
    have hr (M : Mat) : ((parity e).mapMatrix M)ᵀ = (parity e).mapMatrix Mᵀ := rfl
    rw [hr,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,
      s.symmetric,Matrix.mul_assoc]
  rw [Gauge.difference,hs,← sq,s.trace_power p he,(coordinates he _).1]
  rfl

theorem imaginary (he : Ortho e) :
    |(Matrix.trace (s.rest p e ^ 2)).im| = |(s.scalar p).im| := by
  rw [s.trace_power p he,(coordinates he _).2,abs_mul,scalar]
  rcases dichotomy he with h|h <;> simp [h]


end Model

end
end Tidal.Geometry
