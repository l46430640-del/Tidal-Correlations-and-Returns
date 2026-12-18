import Tidal.Fan.Access

open Set Filter Topology Real
namespace Tidal.Fan
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near Sign side)

variable {H E : Set ℝ} {f : ℝ → ℝ} {l : ℝ}

/-- Along the chosen direction every phase target at distance ≤ r
can be reached to within r/200 on the same set of steps. -/
def Reach (f : ℝ → ℝ) (l σ R r : ℝ) (H : Set ℝ) :=
  ∀ z, σ*(z-f l) ∈ Icc 0 r →
    ∃ ε ∈ H, ε ∈ Ioo 0 (R*r) ∧ |f (l+ε)-z| < r/200

theorem reach (h : Echo.Uniform E f) (hl : l ∈ E) (hd : RightFull H)
    (ht : ∀ ε ∈ H, l+ε ∈ E) :
    ∃ σ, Sign σ ∧ (∀ᶠ ε in 𝓝[>] (0:ℝ), l+ε ∈ E → 0 < σ*(f (l+ε)-f l)) ∧
      ∃ R > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), Reach f l σ R r H := by
  obtain ⟨σ,hs,ho,ha⟩ := access h hl hd ht
  refine ⟨σ,hs,ho,?_⟩
  simpa only [Reach,div_eq_mul_inv,one_mul,mul_comm (200:ℝ)⁻¹] using
    ha.aim hd ht (by norm_num : 0 < (1:ℝ)/200)

end
end Tidal.Fan
