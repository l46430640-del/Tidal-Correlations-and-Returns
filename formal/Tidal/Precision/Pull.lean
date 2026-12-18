import Tidal.Precision.Small

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

open scoped Matrix.Norms.Frobenius

/-- Undo the (possibly arbitrarily large) common units and boost. -/
def pull (v : Velocity) (c : ℂ) (M : Mat) : Mat :=
  c⁻¹ • ((Boost.matrix v)ᵀ * M * Boost.matrix v)

theorem unroll {v : Velocity} {c : ℂ} (hv : v.unit) (hc : c ≠ 0) (N : Mat) :
    special (pull v c N) = special N ∧ (invariant (pull v c N) ≠ 0 ↔ invariant N ≠ 0) := by
  have ho := mul_eq_one_comm.mp (Boost.orthogonal hv)
  unfold pull
  rw [Tides.units (inv_ne_zero hc),change ho,invariant_smul,invariant,invariant]
  exact ⟨rfl,by
    rw [show (Boost.matrix v)ᵀ * N * Boost.matrix v =
      (Boost.matrix v)ᵀ * N * (Boost.matrix v)ᵀᵀ by rw [Matrix.transpose_transpose],
      Gauge.rotate (by rw [Matrix.transpose_transpose,ho]),Matrix.trace_mul_cycle,
      Matrix.transpose_transpose,ho,one_mul,mul_ne_zero_iff,and_iff_right (pow_ne_zero _ (inv_ne_zero hc))]⟩

theorem error_identity {v : Velocity} {c : ℂ} (hv : v.unit) (hc : c ≠ 0)
    (M N : Mat) :
    let u : ℂ := Optics.amp v
    let E := ((u^2*c)⁻¹) • (c • turn v M - N)
    M - pull v c N = (u • Boost.matrix v)ᵀ * E * (u • Boost.matrix v) := by
  have hu : (Optics.amp v:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero hv.1.ne')
  dsimp only
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hh : (Optics.amp v:ℂ) * ((↑(Optics.amp v)^2*c)⁻¹ * ↑(Optics.amp v)) = c⁻¹ := by
    field_simp
  rw [hh,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_smul,
    inv_mul_cancel₀ hc,one_smul,turn,← mul_assoc,← mul_assoc,Boost.orthogonal hv,
    one_mul,mul_assoc,Boost.orthogonal hv,mul_one,pull]

theorem bound {v : Velocity} {c : ℂ} (hv : v.unit) (hc : c ≠ 0)
    {M N : Mat} {δ : ℝ}
    (he : Optics.weight (c • turn v M-N) ≤ δ * Optics.weight (c • turn v M)) :
    Optics.weight (((↑(Optics.amp v)^2*c:ℂ)⁻¹) • (c • turn v M - N)) ≤
      δ / Optics.amp v^4 * Optics.weight (attenuate v M) := by
  have hu : 0 < Optics.amp v := div_pos one_pos hv.1
  have hn := norm_pos_iff.mpr hc
  rw [frobenius,frobenius,norm_smul,norm_inv,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hu,attenuate,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  rw [frobenius,frobenius,norm_smul] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  field_simp

end
end Tidal.Precision
