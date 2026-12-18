import Tidal.Boost.Orthogonal

open Set Filter Topology Real
namespace Tidal.Boost
noncomputable section
open Turn Tidal.Frame Particle Tides
open scoped Classical Matrix

theorem regular {v : Velocity} (hv : v.unit) {r : Polar} (hr : r.valid)
    {ℓ : ℝ} (hl : 0 < ℓ) : Matrix.trace ((rest r ℓ v)^2) ≠ 0 ↔ quad (data r) ≠ 0 := by
  have h := orthogonal hv
  rw [rest,sq]
  simp only [← mul_assoc]
  rw [mul_assoc (_*_) _ (matrix _),h,mul_one,
    mul_assoc (matrix _) _ (physical _ _),Matrix.trace_mul_cycle,h,one_mul,← sq]
  exact physical_nonzero hr hl

end
end Tidal.Boost
