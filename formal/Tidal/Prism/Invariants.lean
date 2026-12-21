import Tidal.Prism.Diagonal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

open scoped Matrix

theorem trace_back {c s : ℂ} (hu : c^2+s^2 = 1) (D : Fin 3 → ℂ) (m : ℕ) :
    Matrix.trace (back c s D ^ m) = D 0 ^ m + D 1 ^ m + D 2 ^ m := by
  have ht : back c s D ^ m = (axes c s)ᵀ * Matrix.diagonal D ^ m * axes c s := by
    induction m with
    | zero => simp [(orthogonal hu).2]
    | succ m ih =>
      rw [pow_succ,ih,pow_succ]
      simp only [back,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (axes c s) _,(orthogonal hu).1,Matrix.one_mul]
  rw [ht,Matrix.trace_mul_cycle,(orthogonal hu).1,Matrix.one_mul,Matrix.diagonal_pow,
    Matrix.trace_diagonal,Fin.sum_univ_three]
  rfl

theorem signs {N k σ : ℂ} (hs : σ = 1 ∨ σ = -1)
    (he : 4*N*(1-N) = k^2) :
    let D := arc N k σ
    D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 = 4*(1-σ*k)*(2-σ*k) ∧
    D 0 ^ 3 + D 1 ^ 3 + D 2 ^ 3 = -12*k*(1-σ*k)^2 := by
  rcases hs with rfl|rfl <;> simp [arc] <;> constructor
  · linear_combination -2*he
  · linear_combination (6-6*k)*he
  · linear_combination -2*he
  linear_combination (-6-6*k)*he

theorem invariants {c s : ℝ} (hu : c^2+s^2 = 1) (hx : 1 < x) (σ : Side) :
    let W := back (c:ℂ) s (arc (major x) (1/x:ℝ) ↑(σ.sign : ℝ))
    let r := 1-(σ.sign:ℝ)*(1/x)
    Matrix.trace (W^2) = (↑(4*r*(1+r):ℝ):ℂ) ∧ Matrix.trace (W^3) = (↑(-12*(1/x)*r^2:ℝ):ℂ) := by
  have h : (c:ℂ)^2+(s:ℂ)^2 = 1 := by exact_mod_cast hu
  have hh : ↑(σ.sign:ℝ) = (1:ℂ) ∨ ↑(σ.sign:ℝ) = (-1:ℂ) := by
    rcases σ.cases_sign with hn|hn <;> simp [hn]
  have hq : 4*(major x:ℂ)*(1-major x) = (↑(1/x:ℝ):ℂ)^2 := by exact_mod_cast product hx
  dsimp only
  rw [trace_back h,trace_back h,(signs hh hq).1,(signs hh hq).2]
  push_cast
  constructor <;> ring

theorem real_back (c s N k w : ℝ) (i j : Fin 3) :
    (back (c:ℂ) s (arc N k w) i j).im = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [back,axes,arc,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal]

end
end Tidal.Prism
