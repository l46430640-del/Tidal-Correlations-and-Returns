import Tidal.Paths.Causal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

def Bounded (s : Model) (T x : ℝ → ℝ) (a b M : ℝ) :=
  0 < M ∧ ∀ t ∈ Icc a b, speed s (T t,x t) ≤ M ∧ s.N (T t,x t) ≤ M

variable {s : Model}

theorem Past.bounds (h : Past s a b T x τ) : ∃ M, Bounded s T x a b M := by
  have hp : ContinuousOn (fun t => (T t,x t)) (Icc a b) := by
    rw [← uIcc_of_le h.order]
    exact h.time.continuousOn.prodMk h.position.continuousOn
  have hc : Continuous (speed s) := (Quadrature.sm_a s.solution.driven).continuous
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.order)
    ((hc.max s.smooth_N.continuous).comp_continuousOn hp)
  refine ⟨max (speed s (T t,x t)) (s.N (T t,x t)),lt_max_of_lt_right (s.Npos _),?_⟩
  exact fun _ hu => max_le_iff.mp (ht hu)

theorem components {u v : ℝ} (hm : 0 < M) (ht : 0 ≤ t)
    (h : (u/M)^2+(v/M)^2 ≤ t^2) :
    |u| ≤ M*t ∧ |v| ≤ M*t := by
  have hin (y : ℝ) (hy : (y/M)^2 ≤ t^2) : |y| ≤ M*t := by
    rw [mul_comm,← div_le_iff₀ hm,← abs_of_pos hm,← abs_div]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ht
    rw [sq_abs]
    exact hy
  exact ⟨hin _ (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h),
    hin _ (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h)⟩

theorem Past.distance (h : Past s a b T x τ) (hm : Bounded s T x a b M)
    (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) :
    dist (x i) (x j) ≤ M*dist (T i) (T j) ∧ dist (τ i) (τ j) ≤ M*dist (T i) (T j) := by
  wlog hji : j ≤ i generalizing i j
  · rw [dist_comm (x _),dist_comm (τ _),dist_comm (T _)]
    exact this hj hi (le_of_not_ge hji)
  have hu := h.secant hj.1 hi.2 hji (fun t ht => hm.2 t (Icc_subset_Icc hj.1 hi.2 ht))
  have hh := sub_nonneg.mpr (h.mono hj hi hji)
  simp only [Real.dist_eq,abs_of_nonneg hh]
  exact components hm.1 hh hu

theorem Past.same (h : Past s a b T x τ) (hi : i ∈ Icc a b) (hj : j ∈ Icc a b)
    (he : T i = T j) : x i = x j ∧ τ i = τ j := by
  obtain ⟨_,hm⟩ := h.bounds
  have hh := h.distance hm hi hj
  rw [he,dist_self,mul_zero] at hh
  exact ⟨dist_le_zero.mp hh.1,dist_le_zero.mp hh.2⟩

end
end Tidal.Paths
