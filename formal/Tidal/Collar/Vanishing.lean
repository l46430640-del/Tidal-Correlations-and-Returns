import Tidal.Collar.Algebra

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
/-- Integrating a controlled error with zero central value gives back
one power of the width, simultaneously at all the weighted orders. -/
theorem integrate (h : Sized b d k (fun i => deriv (f i)))
    (hf : On b (fun i x => ContDiffAt ℝ ∞ (f i) x))
    (hz : ∀ᶠ i in b.s.l, f i 0 = 0) : Sized b (d+1) (k+1) f := by
  obtain ⟨p,hp⟩ := h.bound
  refine ⟨_,power_bound _ p,?_⟩
  unfold On at *
  filter_upwards [hf,hz,hp] with i hi h₀ hh x hx
  refine Control.up (hi _ hx) ?_ ?_
  · have he := Weighted.mvt hx (fun t ht => (hi t ht).differentiableAt (by simp))
      (fun t ht => (hh t ht).value)
    rwa [h₀,sub_zero,mul_assoc,← pow_succ] at he
  · have he := (hh x hx).scale (b.w i)
    rwa [abs_of_pos (b.pos i),mul_comm (b.w i),mul_assoc,← pow_succ] at he

theorem Sized.tiny_factor (h : Sized b d k f) {z : α → ℝ}
    (hz : ∀ᶠ i in b.s.l, |z i| ≤ b.w i) :
    Sized b (d+1) k (fun i x => z i*f i x) := by
  obtain ⟨p,hp⟩ := h.bound
  refine ⟨_,power_bound _ p,(hp.and hz).mono fun i hi x hx => ?_⟩
  apply ((hi.1 x hx).scale _).mono
  rw [mul_comm |z i|,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hi.2 (hi.1 x hx).nonneg

end
end Tidal.Collar
