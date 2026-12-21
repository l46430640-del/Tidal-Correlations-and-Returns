import Tidal.Sundial.All

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Sundial
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux
open scoped Classical Filter
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {v : ℝ → Velocity}
  {x C L B K δ t u c : ℝ} {i k : ℕ} {J : ℕ → ℕ}

theorem close {F X ε : ℝ} (hx : 0 < X) (he : |F/X-1| ≤ ε) : |F-X| ≤ ε*X := by
  rwa [div_sub_one hx.ne',abs_div,abs_of_pos hx,div_le_iff₀ hx] at he

/-- Comparing the two readings bounds the unobserved tail in units of
the actual time left, uniformly in the second observation. -/
theorem residual {F ε : ℝ} (h : Rest.Clock o γ v) (ht : 0 ≤ t) (hu : t ≤ u)
    (he : ε < 1) (h₁ : |F/Duration.left o γ v t-1| ≤ ε)
    (h₂ : |F/(proper o γ v u-proper o γ v t)-1| ≤ ε) :
    0 < Duration.left o γ v u ∧
    Duration.left o γ v u ≤ 2*ε*Duration.left o γ v t := by
  have hp := (h.limit (ht.trans hu)).1
  have hl : t < u := by
    rcases hu.eq_or_lt with rfl|hl
    · simp only [sub_self,div_zero,zero_sub,abs_neg,abs_one] at h₂
      exact (he.not_ge h₂).elim
    exact hl
  have ha := (abs_le.mp (close (h.limit ht).1 h₁)).1
  have hb := (abs_le.mp (close (sub_pos.mpr (h.strict ht (ht.trans hu) hl)) h₂)).2
  have hc := mul_nonneg ((abs_nonneg _).trans h₁) hp.le
  refine ⟨hp,?_⟩
  unfold Duration.left at *
  linarith only [ha,hb,hc]

end
end Tidal.Sundial
