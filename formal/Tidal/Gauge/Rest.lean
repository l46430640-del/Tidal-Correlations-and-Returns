import Tidal.Gauge.Invariants

open Set Filter Topology Real
namespace Tidal.Gauge
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Boost
open scoped Matrix Classical

/-! Changing the measuring axes for a fixed velocity acts by a *real*
orthogonal matrix. Only this smaller change of frame preserves the
projector norms. -/

def spatial (e : Axis → Four) (v : Velocity) := timed e * (matrix v)ᵀ

structure Rotation (U : Mat) : Prop where
  ortho : Uᵀ * U = 1
  real : Uᴴ = Uᵀ

variable {e : Axis → Four} {v : Velocity}

theorem rotation (h : Ortho e) (hv : v.unit) (ht : e O = v.atAxis) :
    Rotation (spatial e v) := by
  constructor
  · rw [spatial,Matrix.transpose_mul,Matrix.transpose_transpose,mul_assoc,
      ← mul_assoc (timed e)ᵀ,orthogonal h,one_mul,mul_eq_one_comm.mp (Boost.orthogonal hv)]
  ext i j : 1
  simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,spatial,Matrix.mul_apply,
    timed,Matrix.of_apply,← electric_pair hv,ht,show boost v O = v.atAxis from rfl,contraction]
  simp

theorem rest_change (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e) (hv : v.unit) :
    measured g p e = (parity e).mapMatrix
      (spatial e v * Vacuum.reading g p v * (spatial e v)ᵀ) := by
  have hb : Ortho (boost v) := orthonormal hv
  have ha : Vacuum.reading g p v = matrix v * canonical g p * (matrix v)ᵀ := by
    change measured g p (boost v) = _
    rw [transform hb,boost_timed hv,parity,if_pos (proper hv)]
    rfl
  rw [transform h,ha,spatial,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [mul_assoc]
  rw [← mul_assoc (matrix v)ᵀ,Boost.orthogonal hv,one_mul,
    ← mul_assoc (matrix v)ᵀ,Boost.orthogonal hv,one_mul]

variable {U M : Mat}

theorem power_eq (h : Rotation U) (M : Mat) : Optics.power (U*M*Uᵀ) = Optics.power M := by
  apply Complex.ofReal_injective
  rw [← Optics.trace_power,← Optics.trace_power,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    ← h.real,Matrix.conjTranspose_conjTranspose,h.real]
  simp only [mul_assoc]
  rw [← mul_assoc Uᵀ U,h.ortho,one_mul,← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle,
    ← mul_assoc,h.ortho,one_mul]

theorem unmapped (e : Axis → Four) (M : Mat) :
    Optics.power ((parity e).mapMatrix M) = Optics.power M := by
  simp only [Optics.power,RingHom.mapMatrix_apply,Matrix.map_apply,Complex.normSq_eq_norm_sq,norm]

end
end Tidal.Gauge
