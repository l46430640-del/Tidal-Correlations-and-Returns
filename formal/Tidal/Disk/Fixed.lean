import Tidal.Disk.Picard

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
open Window

namespace Contraction

variable {w : Window} {T : (ℝ → X → E) → ℝ → X → E}
  {t : ℝ} {x : X} (h : Contraction w T)
include h

theorem gradients (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    Tendsto (fun n => fderiv ℂ (iterate T n t) x) atTop
      (𝓝 (fderiv ℂ (solution T t) x)) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n / 2 / r) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 2).div_const r
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm, dist_eq_norm_sub, ← fderiv_sub (h.regular.diff t ht x hx)
    ((h.small n).1.diff t ht x hx)]
  refine (cauchy hr (by positivity : 0 ≤ (1/2:ℝ)^n / 2) (fun y hy =>
    (h.regular.diff t ht y (hs hy)).sub ((h.small n).1.diff t ht y (hs hy))) ?_).trans_lt hn
  intro y hy
  rw [Pi.sub_apply, ← dist_eq_norm_sub]
  exact h.error n ht (hs (sphere_subset_closedBall hy))

theorem bound : Small w (solution T) := by
  refine ⟨h.regular, ?_, ?_⟩
  · intro t ht x hx
    exact le_of_tendsto' (h.converges ht hx).norm fun n => (h.small n).2.val t ht x hx
  · intro t ht x hx
    exact le_of_tendsto' (h.gradients ht hx).norm fun n => (h.small n).2.grad t ht x hx

theorem remainder (n : ℕ) :
    Estimate w (solution T - iterate T n) ((1/2:ℝ)^n / 2) := by
  constructor
  · intro t ht x hx
    exact dist_eq_norm_sub (solution T t x) (iterate T n t x) ▸ h.error n ht hx
  · intro t ht x hx
    rw [Pi.sub_apply, fderiv_sub (h.regular.diff _ ht _ hx) ((h.small n).1.diff _ ht _ hx)]
    apply le_of_tendsto' (((h.gradients ht hx).comp (tendsto_add_atTop_nat n)).sub_const
      (fderiv ℂ (iterate T n t) x)).norm
    intro m
    exact (h.distance n m).diff (h.small _).1 (h.small _).1 ht hx

/-- The limit solves the equation on each moving disk, with no conditions on
the arbitrary extension of a representative outside that disk. -/
theorem fixed (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    solution T t x = T (solution T) t x := by
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n / 2 / 2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 2).div_const 2
  apply tendsto_nhds_unique ((h.converges ht hx).comp (tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
  change dist (iterate T (n+1) t x) _ < ε
  rw [step, dist_comm, dist_eq_norm_sub]
  exact ((h.contract h.bound (h.small n) (by positivity) (h.remainder n)).val _ ht _ hx).trans_lt hn

end Contraction

end
end Tidal.Disk
