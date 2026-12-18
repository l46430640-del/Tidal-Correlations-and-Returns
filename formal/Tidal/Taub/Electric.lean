import Tidal.Taub.Powers

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame Tides
open scoped Classical Matrix

open Instant Axis

variable {q : ℝ} (hq : 0 < q)

def value (x : ℝ) := x*(1-x)

theorem electric (u : ℝ) :
    let m := diagonal hq
    m.roots u = ((1+κ q:ℝ):ℂ)^2 •
      ![(value (lo q):ℂ),(value (hi q):ℂ),(value (mid q):ℂ)] := by
  have hc : α q*(1-α q) = κ q^2 := by unfold α κ; field_simp; ring
  have hl (x : ℝ) : (1+κ q)^2*value x = ((1+κ q)*x)*(1+κ q-(1+κ q)*x) := by
    rw [value]; ring
  obtain ⟨he,hf,hg⟩ := exponents (q := q)
  have h₁ : -κ q*(1-2*(-κ q)) = (1+κ q)^2*value (lo q) := by rw [hl,he]; ring
  have h₂ : -κ q*(-κ q-(1-α q)) = (1+κ q)^2*value (hi q) := by
    rw [hl,hf]; linear_combination -hc
  have h₃ : -κ q*(-κ q-α q) = (1+κ q)^2*value (mid q) := by
    rw [hl,hg]; linear_combination -hc
  funext i
  simp only [Profile.roots,(factors hq u).2.1,show (diagonal hq).N = α q from rfl,
    Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · simpa using congrArg Complex.ofReal h₁
  · simpa using congrArg Complex.ofReal h₂
  simpa using congrArg Complex.ofReal h₃

def tidal (q : ℝ) : Tides.Mat := Matrix.diagonal
  ![(value (lo q):ℂ),(value (hi q):ℂ),(value (mid q):ℂ)]

theorem physical (u : ℝ) :
    let m := diagonal hq
    Tides.physical (m.state u) (m.vol u) = ((left hq u:ℂ)^2)⁻¹ • tidal q := by
  dsimp only
  rw [Tides.physical,Profile.diagonal,electric,Matrix.diagonal_smul,smul_smul,
    left,Complex.ofReal_div,div_pow,inv_div,div_eq_mul_inv,mul_comm]
  rfl

end
end Tidal.Taub
