import Tidal.Projection.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Tidal.Frame
variable {e : Axis → Boost.Four}

theorem reframe_adjoint (hu : Gauge.Rotation U) (e : Axis → Boost.Four) (M : Mat) :
    (reframe e U M)ᴴ = reframe e U Mᴴ := by
  have hr : (Uᵀ)ᴴ = U := by rw [← hu.real,Matrix.conjTranspose_conjTranspose]
  have hh (N : Mat) : ((Gauge.parity e).mapMatrix N)ᴴ = (Gauge.parity e).mapMatrix Nᴴ := by
    ext i j : 1
    simp only [Matrix.conjTranspose_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    unfold Gauge.parity
    split <;> simp
  rw [reframe,hh,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hr,hu.real,← mul_assoc,reframe]

theorem foot_triad (hu : Gauge.Rotation U) (e : Axis → Boost.Four) (M : Mat) :
    foot (reframe e U M) = reframe e U (foot M) := by
  have hp : power (reframe e U M) = power M := by rw [reframe,Gauge.unmapped,Gauge.power_eq hu]
  have hq := (rotated hu (e := e) M).2.1
  have hr : slack (reframe e U M) = slack M := by rw [slack,hp,hq,Gauge.norm,slack]
  rw [foot,base,hp,hr,slope,hq,hp,hr,reframe_adjoint hu]
  simp only [reframe,foot,base,slope,Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,
    Gauge.map_smul,Gauge.fixes,map_sub,map_div₀]

theorem defect_triad (hu : Gauge.Rotation U) (e : Axis → Boost.Four) (M : Mat) (fast : Prop) :
    defect (reframe e U M) fast = defect M fast := by
  rw [defect,foot_triad hu]
  simp only [defect,Critical.third,model,base,slack,reframe,Precision.invariant,← map_pow,Gauge.unmapped,
    Gauge.rotate hu.ortho,Gauge.power_eq hu,Gauge.trace,Gauge.norm,
    Matrix.trace_mul_cycle,hu.ortho,one_mul]

end
end Tidal.Projection
