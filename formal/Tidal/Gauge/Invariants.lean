import Tidal.Gauge.Action

open Set Filter Topology Real
namespace Tidal.Gauge
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Boost
open scoped Matrix Classical

variable {e : Axis → Four} {M U : Mat}

theorem map_smul (e : Axis → Four) (a : ℂ) (M : Mat) :
    (parity e).mapMatrix (a • M) = parity e a • (parity e).mapMatrix M :=
  Matrix.ext fun i j => map_mul (parity e) a (M i j)

theorem trace (e : Axis → Four) (M : Mat) :
    Matrix.trace ((parity e).mapMatrix M) = parity e (Matrix.trace M) := by
  simp only [Matrix.trace,Matrix.diag_apply,RingHom.mapMatrix_apply,Matrix.map_apply,map_sum]

theorem rotate (h : Uᵀ*U = 1) (M : Mat) (k : ℕ) :
    (U*M*Uᵀ)^k = U*M^k*Uᵀ := by
  induction k with
  | zero => rw [pow_zero,pow_zero,mul_one,mul_eq_one_comm.mp h]
  | succ k ih => rw [pow_succ,ih,pow_succ,← mul_assoc,← mul_assoc,mul_assoc _ _ U,h,mul_one,mul_assoc U]

theorem trace_power (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e) (k : ℕ) :
    Matrix.trace (measured g p e ^ k) = parity e (Matrix.trace (canonical g p ^ k)) := by
  rw [transform h,← map_pow,trace,rotate (orthogonal h),Matrix.trace_mul_cycle,
    orthogonal h,one_mul]

theorem special_eq (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e) :
    special (measured g p e) = parity e (special (canonical g p)) := by
  simp only [special,trace_power g p h,map_div₀,map_mul,map_pow,map_ofNat]

theorem eigen_map (e : Axis → Four) (M : Mat) (z : ℂ) :
    Eigen ((parity e).mapMatrix M) (parity e z) ↔ Eigen M z := by
  rw [Eigen,Eigen]
  symm
  rw [← map_eq_zero_iff (parity e) (parity e).injective, RingHom.map_det,
    map_sub,map_smul,map_one]

theorem moduli_map (e : Axis → Four) (M : Mat) :
    moduli ((parity e).mapMatrix M) = moduli M := by
  ext r
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨parity e z,(eigen_map e M _).mp ?_,norm e _⟩
    rwa [equiv]
  rintro ⟨z,hz,rfl⟩
  exact ⟨parity e z,(eigen_map e M _).mpr hz,norm e _⟩

theorem moduli_rotate (h : Uᵀ*U = 1) (M : Mat) : moduli (U*M*Uᵀ) = moduli M := by
  unfold moduli
  simp only [similar h]

theorem moduli_eq (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e) :
    moduli (measured g p e) = moduli (canonical g p) := by
  rw [transform h,moduli_map,moduli_rotate (orthogonal h)]

theorem observer (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e) {v : Velocity}
    (hv : v.unit) :
    special (measured g p e) = parity e (special (Vacuum.reading g p v)) ∧
    moduli (measured g p e) = moduli (Vacuum.reading g p v) ∧
    Spectral.ratio (measured g p e) = Spectral.ratio (Vacuum.reading g p v) := by
  change _ = parity e (special (measured g p (boost v))) ∧
    moduli _ = moduli (measured g p (boost v)) ∧ Spectral.ratio _ = Spectral.ratio (measured g p (boost v))
  have hb : Ortho (boost v) := orthonormal hv
  rw [special_eq g p h,special_eq g p hb,moduli_eq g p h,moduli_eq g p hb,Spectral.ratio,Spectral.ratio,
    moduli_eq g p h,moduli_eq g p hb]
  simp only [parity,proper hv,if_true,RingHom.id_apply,and_self]

end
end Tidal.Gauge
