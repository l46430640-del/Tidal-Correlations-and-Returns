import Tidal.Paths.Realization

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

variable {p q ρ : ℝ}

def dial (x : ℝ) := log (-log x)
def stretch (p q z : ℝ) := p*z + q*z^2
def retarded (p q x : ℝ) := exp (-exp (stretch p q (dial x)))
def ratio (p q z : ℝ) := (p+2*q*z) * exp (stretch p q z-z + (exp z-exp (stretch p q z)))

theorem gain (hp : 1 ≤ p) (hq : 0 ≤ q) (hz : 2 ≤ z) :
    0 < ratio p q z ∧ ratio p q z ≤ 1 := by
  have hp' := zero_lt_one.trans_le hp
  have hz' := zero_lt_two.trans_le hz
  have hk : 0 ≤ stretch p q z-z := by
    unfold stretch
    linarith only [mul_le_mul_of_nonneg_right hp hz'.le,mul_nonneg hq (sq_nonneg z)]
  have he : p+2*q*z ≤ exp (stretch p q z-z) := by
    refine le_trans ?_ (add_one_le_exp _)
    unfold stretch
    linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_left hz (mul_nonneg hq hz'.le),hp]
  unfold ratio
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_⟩
  rw [← exp_add,exp_le_one_iff]
  have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (stretch p q z-z)) (exp_pos z).le
  rw [← exp_add,sub_add_cancel] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (hz.trans (le_trans (le_add_of_nonneg_right
    zero_le_one) (add_one_le_exp z))) hk]

theorem diff_dial (hy : 0 < y) (hy' : y < 1) :
    HasDerivAt dial (-(1/y)/(-log y)) y :=
  (((hasDerivAt_id' y).log hy.ne').neg).log (neg_pos.mpr (log_neg hy hy')).ne'

theorem diff_retarded (p q : ℝ) (hy : 0 < y) (hy' : y < 1) :
    HasDerivAt (retarded p q) (ratio p q (dial y)) y := by
  have h := diff_dial hy hy'
  have he := (h.const_mul p).add ((h.pow 2).const_mul q)
  apply he.exp.neg.exp.congr_deriv
  have hl := neg_pos.mpr (log_neg hy hy')
  have hm : exp (dial y) = -log y := exp_log hl
  simp only [Pi.add_apply,Pi.pow_apply,Pi.neg_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [ratio,exp_add (stretch p q (dial y)-dial y),exp_sub,exp_sub,hm,exp_neg (log y),exp_log hy,
    exp_neg (exp _)]
  unfold stretch
  field_simp

end
end Tidal.Paths
