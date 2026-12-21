import Tidal.Disk.Envelope

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ X] [CompleteSpace E]
open Window

variable {S : Set ℝ} {ε : ℝ → ℝ} {I : Segment S} {b : Envelope S ε}
  {t : ℝ} {x : X}


namespace Evolution

variable (q : Evolution (b.window I) X E)

theorem interior {r : ℝ} (ht : t ∈ S) (hr : 0 < r) (hx : ‖x‖ < 3/4 - r^2) :
    ‖q.solve t x‖ ≤ 2/r * remaining S ε t := by
  have hs := b.member I (by nlinarith : ‖x‖ < 3/4) t
  refine (q.tail_estimate ht hs).trans ?_
  have hw := b.weight I hx t
  calc
    _ ≤ 1/64 / r * (b.window I).tail t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hr hw)
        ((b.window I).tail_nonneg _)
    _ = _ := by rw [b.tail I t]; ring

theorem endpoint_estimate (ht : t ∈ S) (hx : ‖x‖ < 1/2) :
    ‖q.solve t x‖ ≤ 4 * remaining S ε t := by
  convert q.interior ht (by norm_num : (0:ℝ) < 1/2)
    (by linarith : ‖x‖ < 3/4 - (1/2:ℝ)^2) using 1
  ring

theorem gradient_estimate (ht : t ∈ S) (hx : ‖x‖ < 1/2) :
    ‖fderiv ℂ (q.solve t) x‖ ≤ 64 * remaining S ε t := by
  have hp : 0 ≤ remaining S ε t := by
    have he := (b.window I).tail_nonneg t
    rw [b.tail I t] at he
    linarith
  refine (cauchy_ball (by norm_num : (0:ℝ) < 1/8) (by positivity : 0 ≤ 8 * remaining S ε t)
    (by linarith : ‖x‖ + 1/8 < 5/8) (fun y hy => q.small.1.diff _ ht _
      (b.member I ((mem_ball_zero_iff.mp hy).trans (by norm_num)) t)) ?_).trans_eq (by ring)
  intro y hy
  rw [mem_ball, dist_zero_right] at hy
  convert q.interior ht (by norm_num : (0:ℝ) < 1/4)
    (by linarith : ‖y‖ < 3/4 - (1/4:ℝ)^2) using 1
  ring

end Evolution

end
end Tidal.Disk
