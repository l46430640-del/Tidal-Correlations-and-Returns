import Tidal.Dial.Radii
import Tidal.Precision.Arbitrary

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

variable {M U : Mat} {v : Velocity} {c : ℂ}

theorem rotated (hu : Uᵀ * U = 1) (M : Mat) :
    small (U*M*Uᵀ) = small M ∧ large (U*M*Uᵀ) = large M ∧ middle (U*M*Uᵀ) = middle M := by
  simp only [small,large,middle,radii,I,J,Gauge.rotate hu,Matrix.trace_mul_cycle,hu,one_mul,
    and_self]

theorem ratios (hv : v.unit) (hc : c ≠ 0) (M : Mat) :
    let N := c • turn v M
    q N = q M ∧ fraction N = fraction M ∧ radius N = radius M ∧
    axis N = 1 - power (attenuate v (M^2))/(power (attenuate v M)*total M) := by
  have ha : (Optics.amp v^2:ℝ) ≠ 0 := pow_ne_zero _ (div_ne_zero one_ne_zero hv.1.ne')
  have hs := scale c (turn v M)
  have hr := rotated (Boost.orthogonal hv) M
  have hd : ‖c‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hc)
  have he : ‖((Optics.amp v^2:ℝ):ℂ)‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr ha))
  have ht : total (c • turn v M) = ‖c‖^2*total M := by
    rw [total,hs.1,hs.2.1,← mul_add,turn,hr.1,hr.2.1,total]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [q,hs.1,hs.2.1,mul_div_mul_left _ _ hd,turn,hr.1,hr.2.1,q]
  · rw [fraction,hs.2.2,ht,mul_div_mul_left _ _ hd,turn,hr.2.2,fraction]
  · rw [radius,hs.1,hs.2.1,ht,mul_pow,mul_mul_mul_comm,← sq (‖c‖^2),
      mul_div_mul_left _ _ (pow_ne_zero _ hd),turn,hr.1,hr.2.1,radius]
  rw [axis,ht,smul_pow,Precision.power_smul,norm_pow,Precision.power_smul,mul_mul_mul_comm,
    ← sq (‖c‖^2),mul_div_mul_left _ _ (pow_ne_zero _ hd),
    attenuate,attenuate,Precision.power_smul,Precision.power_smul,mul_assoc,
    mul_div_mul_left _ _ he,turn,Gauge.rotate (Boost.orthogonal hv)]
  rfl

theorem intensity {r : Polar} {ℓ H : ℝ} (hv : v.unit) (hr : r.valid)
    (hl : 0 < ℓ) (hH : 0 < H) (M : Mat) :
    power (factor r ℓ • turn v M) / Instant.normal H ℓ v ^ 4 =
      power (attenuate v M) / (16*H^4) := by
  have hg := hv.1
  rw [Precision.power_smul,factor_norm hr,Instant.normal,attenuate,Precision.power_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Optics.amp]
  field_simp
  ring

end
end Tidal.Dial
