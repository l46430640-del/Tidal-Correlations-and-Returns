import Tidal.Surge.Tensors
import Tidal.Optics.Power

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}
open Tidal.Frame
variable {θ : ℝ}
open Rigidity Tides
open scoped Matrix
variable {r : Polar} {ℓ : ℝ}

def observation (o : Orbit) (t θ : ℝ) := physical (pose o t θ) (lapse o t θ)

theorem peak_scalar (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    let L := lapse o t θ
    8*L^4*(scalar o (t,θ)).re = 3*o.e t^2-a₀ o t ∧
    8*L^4*(scalar o (t,θ)).im = -spin (o.s t) θ*a₁ o t := by
  have hℓ := lapse_pos ht θ
  have hz : spin (o.s t) θ^2 = 1 := by simpa [hh] using angle_unit (o.s t) θ
  have hw : spin (o.s t) θ^4 = 1 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,hz,one_pow]
  rw [scalar_eq (x := (t,θ)) ht]
  simp only [even,odd,coeff_eq (x := (t,θ)) ht,Rigidity.realPart,slopePart,h,z,hh,hz,hw,a₂]
  constructor <;> field_simp <;> ring

theorem peak_powers (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    let L := lapse o t θ
    8*L^4 * Optics.electric (observation o t θ) = 3*o.e t^2 ∧
    8*L^4 * Optics.magnetic (observation o t θ) = a₀ o t := by
  have hℓ := lapse_pos ht θ
  have hr := pose_valid ht θ
  have he : (4*lapse o t θ^2)^2*Optics.electric (observation o t θ) = 6*o.e t^2 := by
    have ha := strength hr hh
    rw [factored_eq hr hℓ] at ha
    simpa only [Optics.electric,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      mul_pow,← Finset.mul_sum] using! ha
  have hd := Gauge.difference (physical (pose o t θ) (lapse o t θ))
  rw [symmetric hr,← sq] at hd
  change Optics.electric (observation o t θ)-Optics.magnetic (observation o t θ) =
    (scalar o (t,θ)).re at hd
  constructor
  · linarith only [he]
  linarith only [he,(peak_scalar ht hh).1,congrArg (fun x => 8*lapse o t θ^4*x) hd]

theorem peak_negative (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    (scalar o (t,θ)).re < 0 := by
  have h := (peak_scalar ht hh).1
  exact neg_of_mul_neg_right (h.trans_lt (sub_neg.mpr (dominance ht))) (by positivity)

theorem peak_balance (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    1 < Optics.balance (observation o t θ) ∧
    Optics.balance (observation o t θ) = a₀ o t / (3*o.e t^2) := by
  have he : 0 < o.e t :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)
  have hl := lapse_pos ht θ
  obtain ⟨hu,hv⟩ := peak_powers ht hh
  have h : Optics.balance (observation o t θ) = a₀ o t / (3*o.e t^2) := by
    rw [← hv,← hu,mul_div_mul_left _ _ (by positivity)]
    rfl
  exact ⟨h.symm ▸ (one_lt_div (by positivity : (0:ℝ) < 3*o.e t^2)).mpr (dominance ht),h⟩

end
end Tidal.Surge
