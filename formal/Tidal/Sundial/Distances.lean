import Tidal.Sundial.Simple

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Sundial
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux
open scoped Classical Filter
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {v : ℝ → Velocity}
  {x C L B K δ t u c : ℝ} {i k : ℕ} {J : ℕ → ℕ}

/-- Tracelessness controls all three spectral gaps on the full circle. -/
theorem gaps {W₁ W₂ W₃ : ℂ} {q : ℝ} (ht : W₁+W₂+W₃ = 0) (hr : ‖W₃‖ = q*‖W₂‖) :
    |q-2| * ‖W₂‖ ≤ ‖W₁-W₂‖ ∧ (2*q-1)*‖W₂‖ ≤ ‖W₁-W₃‖ ∧
      (q-1)*‖W₂‖ ≤ ‖W₂-W₃‖ := by
  have h₁ := abs_norm_sub_norm_le W₃ (-(2*W₂))
  have h₂ := norm_sub_norm_le (-(2*W₃)) W₂
  rw [norm_neg,norm_mul,Complex.norm_ofNat,hr,
    show W₃- -(2*W₂) = -(W₁-W₂) by linear_combination ht,norm_neg] at h₁
  rw [norm_neg,norm_mul,Complex.norm_ofNat,hr,
    show -(2*W₃)-W₂ = W₁-W₃ by linear_combination -ht] at h₂
  refine ⟨by rwa [← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _)] at h₁,
    by linarith only [h₂],?_⟩
  rw [sub_mul,one_mul,← hr,norm_sub_rev]
  exact norm_sub_norm_le ..

end
end Tidal.Sundial
