import Tidal.Surge.Tensors

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

/-- The two transverse entries have the same complex line. Either
nonzero entry selects an orientation on it, including at the poles. -/
def choose (M : Mat) := if M 0 2 = 0 then M 1 2 else M 0 2
def phase (M : Mat) := choose M/↑‖choose M‖
def turn (M : Mat) (i j : Fin 3) := conj (phase M)*M i j

theorem orient (hz : ‖z‖ = 1) (hx : x ≠ 0) :
    ∃ σ : ℝ, σ^2 = 1 ∧ (x:ℂ)*z/↑‖(x:ℂ)*z‖ = σ*z := by
  rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have he : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rcases hx.lt_or_gt with h|h
  · refine ⟨-1,by norm_num,?_⟩
    rw [abs_of_neg h,Complex.ofReal_neg,Complex.ofReal_neg,Complex.ofReal_one]
    field_simp
  refine ⟨1,by simp,?_⟩
  rw [abs_of_pos h,Complex.ofReal_one]
  field_simp

theorem chosen (hz : ‖z‖ = 1) (he : 0 < x^2+y^2)
    (h₁ : M 0 2 = (x:ℂ)*z) (h₂ : M 1 2 = (y:ℂ)*z) :
    choose M ≠ 0 ∧ ∃ σ : ℝ, σ^2 = 1 ∧ phase M = σ*z := by
  have hv : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  unfold phase choose
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by intro h; simp [hx,h] at he
    rw [if_pos (by simp [h₁,hx]),h₂]
    exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) hv,orient hz hy⟩
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) hv
  rw [if_neg (h₁.trans_ne hn),h₁]
  exact ⟨hn,orient hz hx⟩

theorem unpack (hz : ‖z‖ = 1) (h : phase M = ↑σ*z)
    {i j : Fin 3} {y : ℂ} (he : M i j = z*y) :
    turn M i j = (σ:ℂ)*y := by
  rw [turn,h,he,map_mul,Complex.conj_ofReal,mul_assoc,← mul_assoc (conj z),
    Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_mul]

end
end Tidal.Snapshot
