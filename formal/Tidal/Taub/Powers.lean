import Tidal.Taub.Diagonal

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame Tides
open scoped Classical Matrix

open Instant Axis

variable {q : ℝ} (hq : 0 < q)

theorem normalized_form (u r : ℝ) (v : Axis → ℝ) :
    let m := diagonal hq
    let V := m.vol u
    m.form u r v O = V*v O ∧
    m.form u r v X = V^lo q*v X ∧
    m.form u r v Y = V^hi q*v Y ∧
    m.form u r v B = V^mid q*v B := by
  obtain ⟨_,_,ha,hv⟩ := factors hq u
  obtain ⟨he,hf,hg⟩ := exponents (q := q)
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [Profile.form,show (diagonal hq).twist = 0 from mul_zero _,zero_mul,
      add_zero,ha,hv,← exp_mul,div_eq_inv_mul,← exp_neg]
    rw [show -(-(κ q*u)) = -((1+κ q)*u)*lo q by linear_combination u*he]
  · simp only [Profile.form,Profile.b,ha,hv,← exp_mul,← exp_add]
    rw [show (diagonal hq).N = α q from rfl,
      show -α q*u + -(κ q*u) = -((1+κ q)*u)*hi q by linear_combination u*hf]
  simp only [Profile.form,Profile.b,ha,hv,← exp_mul,← exp_add]
  rw [show (diagonal hq).N = α q from rfl,
    show -(1-α q)*u + -(κ q*u) = -((1+κ q)*u)*mid q by linear_combination u*hg]

/-- In powers of the proper time left, after one constant
rescaling of the three spatial coordinates. -/
theorem cosmic (u : ℝ) (p : ℝ) :
    (diagonal hq).vol u ^ p = (1+κ q)^p * left hq u ^ p := by
  have hk : 0 < κ q := by unfold κ; positivity
  rw [← mul_rpow (by positivity) (clock hq u).1.le,left,mul_div_cancel₀ _ (by positivity)]

end
end Tidal.Taub
