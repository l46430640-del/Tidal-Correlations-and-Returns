import Tidal.SliceRank.Triple
import Tidal.Matrix.Measure

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Circuit (wave)
open Complex (I)

theorem expression (ht : o.a ≤ t) (θ : ℝ) :
    scalar o (t,θ) = (coeff o (t,θ):ℂ)*wave o t θ^2*
      ((a₀ o t:ℂ)+a₁ o t*wave o t θ+a₂ o t*wave o t θ^2) := by
  have he := Rigidity.parts (a₀ o t) (a₁ o t) (a₂ o t) (h o (t,θ)) (z := Rigidity.z o (t,θ))
  rw [scalar_eq (show o.a ≤ (t,θ).1 from ht),mul_assoc]
  change _ = (coeff o (t,θ):ℂ)* (wave o t θ^2*Circuit.test o t (wave o t θ))
  change wave o t θ^2 * Circuit.test o t (wave o t θ) = _ at he
  rw [he]
  apply Complex.ext <;> simp only [even,odd,Complex.re_ofReal_mul,Complex.im_ofReal_mul]

theorem time_weight (ht : o.a < t) (θ : ℝ) :
    HasDerivAt (fun u => coeff o (u,θ))
      ((4*o.h t-2*o.p t*(wave o t θ).re)*coeff o (t,θ)) t := by
  have hh := lapse_pos ht.le θ
  have he : (fun u => coeff o (u,θ)) =ᶠ[𝓝 t] fun u => (lapse o u θ^4)⁻¹/8 :=
    (lt_mem_nhds ht).mono fun u hu => coeff_eq (x := (u,θ)) hu.le
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! (((dlapse ht.le θ).pow 4).inv (by simp only [Pi.pow_apply]; positivity)).div_const 8 using 1
  rw [coeff_eq (x := (t,θ)) ht.le]
  simp only [tr,pose,Polar.rates,wave,Tides.phase,Pi.pow_apply]
  field_simp
  ring

theorem angle_weight (o : Orbit) (t θ : ℝ) :
    HasDerivAt (fun u => coeff o (t,u))
      (-2*sinh (o.s t)*(wave o t θ).im*coeff o (t,θ)) θ := by
  have hc := cone_pos (o.s t) θ
  have hd := dcone (hasDerivAt_const θ (o.s t)) (hasDerivAt_id' θ)
  convert! ((hd.inv hc.ne').pow 2).const_mul ((o.R t)⁻¹^8*(o.φ t)⁻¹^2) |>.div_const 8 using 1
  simp only [coeff,wave,Tides.phase,pose,spin,Pi.inv_apply,zero_mul,zero_add,one_mul]
  ring

theorem time_phase (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (fun u => wave o u θ) (-I*o.p t*(wave o t θ).im*wave o t θ) t := by
  have hh : HasDerivAt (fun _ : ℝ => θ) (o.R t*0) t := by
    rw [mul_zero]
    exact hasDerivAt_const ..
  have hp := Tides.phase_deriv ht hh
  simpa [Tides.omega,wave,pose,Tides.phase,mul_assoc] using hp

theorem angle_phase (o : Orbit) (t θ : ℝ) :
    HasDerivAt (wave o t) (-I*(cosh (o.s t)-sinh (o.s t)*(wave o t θ).re)*wave o t θ) θ := by
  have h := hasDerivAt_const θ (o.s t)
  have hd := dtilt h (hasDerivAt_id' θ)
  have hg := dspin h (hasDerivAt_id' θ)
  convert! hd.ofReal_comp.add (hg.ofReal_comp.mul_const I) using 1
  · funext u; apply Complex.ext <;> simp [wave,pose,Tides.phase]
  apply Complex.ext <;> simp [wave,pose,Tides.phase,-Complex.ofReal_sinh] <;>
    simp only [div_eq_mul_inv] <;> rw [← one_div,cone_inverse] <;> ring

end
end Tidal.SliceRank
