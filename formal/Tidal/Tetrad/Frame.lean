import Tidal.Geometry.Rest
import Tidal.Replica.Tides
import Tidal.Symmetry.Rescale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

def rotate (e : Axis → Four) (U M : Mat) := (parity e).mapMatrix (U*M*Uᵀ)

def Related (K : ℝ) (M N : Mat) : Prop :=
  0 < K ∧ ∃ e U, Ortho e ∧ Rotation U ∧ N = rotate e U ((K:ℂ)^2 • M)

theorem transform (s : Model) (p : Weaver.Point) (h : Ortho e) (hv : v.unit) :
    s.rest p e = rotate e (spatial e v) (Optics.turn v (s.physical p)) := by
  rw [s.transform p h,rotate,Optics.turn,Gauge.spatial,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [mul_assoc]
  rw [← mul_assoc (Boost.matrix v)ᵀ,Boost.orthogonal hv,one_mul,
    ← mul_assoc (Boost.matrix v)ᵀ,Boost.orthogonal hv,one_mul]

theorem observe (h : Copy s r t x) (hv : v.unit) (he : Ortho e) (ht : e .O = v.atAxis) :
    Related (r.units s) (Boost.rest (r.polar t x) (r.ell t x) v) (s.rest (r.site t x) e) := by
  refine ⟨r.positive s,e,spatial e v,he,Gauge.rotation he hv ht,?_⟩
  rw [transform _ _ he hv,h.physical,Optics.turn,Matrix.mul_smul,Matrix.smul_mul,Boost.rest]

theorem powers (h : Ortho e) (hu : Rotation U) (M : Mat) :
    Optics.electric (rotate e U M) = Optics.electric M ∧
    Optics.magnetic (rotate e U M) = Optics.magnetic M := by
  have h₁ := Gauge.sum (rotate e U M)
  have h₂ := Gauge.difference (rotate e U M)
  rw [rotate,Gauge.unmapped,Gauge.power_eq hu] at h₁
  have he (M : Mat) : ((parity e).mapMatrix M)ᵀ = (parity e).mapMatrix Mᵀ := rfl
  rw [rotate,he,← map_mul,Gauge.trace,(Gauge.coordinates h _).1,Gauge.transpose_product hu.ortho] at h₂
  rw [rotate]
  constructor <;> linarith only [h₁,h₂,Gauge.sum M,Gauge.difference M]

theorem traces (e : Axis → Four) (hu : Rotation U) (M : Mat) (k : ℕ) :
    Matrix.trace (rotate e U M ^ k) = parity e (Matrix.trace (M ^ k)) := by
  rw [rotate,← map_pow,Gauge.trace,Gauge.rotate hu.ortho,Matrix.trace_mul_cycle,
    hu.ortho,one_mul]

theorem index (e : Axis → Four) (hu : Rotation U) (M : Mat) :
    special (rotate e U M) = parity e (special M) := by
  simp only [special,traces e hu,map_div₀,map_mul,map_pow,map_ofNat]

theorem read (e : Axis → Four) (hu : Rotation U) (M : Mat) (low : Bool) :
    Optics.result (rotate e U M) low = Optics.result M low := by
  rw [rotate,Gauge.read_map,Gauge.read_rotate hu]

theorem Related.balance (h : Related K M N) : Optics.balance N = Optics.balance M := by
  obtain ⟨hk,e,U,he,hu,rfl⟩ := h
  refine Eq.trans ?_ (Symmetry.dials hk M).2.1
  rw [Optics.balance,(powers he hu _).1,(powers he hu _).2,Optics.balance]

end
end Tidal.Tetrad
