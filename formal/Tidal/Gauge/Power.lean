import Tidal.Gauge.Projectors
import Tidal.Instant.Formula

open Set Filter Topology Real
namespace Tidal.Gauge
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Boost
open scoped Matrix Classical

open Optics

theorem sum (M : Mat) : Optics.electric M + Optics.magnetic M = power M := by
  simp only [power,Optics.electric,Optics.magnetic,Complex.normSq_apply,
    Finset.sum_add_distrib,sq]

theorem difference (M : Mat) :
    Optics.electric M - Optics.magnetic M = (Matrix.trace (Mᵀ*M)).re := by
  simp only [Optics.electric,Optics.magnetic,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Complex.re_sum,Complex.mul_re,Finset.sum_sub_distrib,sq]
  rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_comm]

theorem transpose_product {U : Mat} (h : Uᵀ*U = 1) (M : Mat) :
    Matrix.trace ((U*M*Uᵀ)ᵀ*(U*M*Uᵀ)) = Matrix.trace (Mᵀ*M) := by
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [mul_assoc]
  rw [← mul_assoc Uᵀ U,h,one_mul,← mul_assoc,← mul_assoc,
    Matrix.trace_mul_cycle,← mul_assoc,h,one_mul]

theorem powers {e : Axis → Four} (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e)
    {v : Velocity} (hv : v.unit) (ht : e O = v.atAxis) :
    Optics.electric (measured g p e) = Optics.electric (Vacuum.reading g p v) ∧
    Optics.magnetic (measured g p e) = Optics.magnetic (Vacuum.reading g p v) := by
  have hu := rotation h hv ht
  have h₁ := sum (measured g p e)
  have h₂ := difference (measured g p e)
  rw [rest_change g p h hv,unmapped,power_eq hu] at h₁
  have he (M : Mat) : ((parity e).mapMatrix M)ᵀ = (parity e).mapMatrix Mᵀ := rfl
  rw [rest_change g p h hv,he,← map_mul,trace,(coordinates h _).1,transpose_product hu.ortho] at h₂
  rw [rest_change g p h hv]
  constructor <;> linarith only [h₁,h₂,sum (Vacuum.reading g p v),difference (Vacuum.reading g p v)]

theorem shapes {e : Axis → Four} (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e)
    {v : Velocity} (hv : v.unit) (low : Bool) :
    Instant.shape (measured g p e) low = Instant.shape (Vacuum.reading g p v) low := by
  simp only [Instant.shape,Instant.U,Spectral.recover,(observer g p h hv).1,(coordinates h _).1]

theorem clocks {e : Axis → Four} (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e)
    {v : Velocity} (hv : v.unit) (ht : e O = v.atAxis) :
    balance (measured g p e) = balance (Vacuum.reading g p v) ∧
    Instant.prediction (measured g p e) = Instant.prediction (Vacuum.reading g p v) := by
  obtain ⟨h₁,h₂⟩ := powers g p h hv ht
  have hs := shapes g p h hv false
  rw [balance,balance,h₁,h₂,Instant.prediction,Instant.prediction,projections g p h hv ht,hs]
  exact ⟨rfl,rfl⟩

end
end Tidal.Gauge
