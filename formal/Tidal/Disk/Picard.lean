import Tidal.Disk.Continuity

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window

def Small (w : Window) (u : ℝ → X → E) := Regular w u ∧ Estimate w u (1/2)

structure Contraction (w : Window) (T : (ℝ → X → E) → ℝ → X → E) : Prop where
  stable : ∀ {u}, Small w u → Small w (T u)
  contract : ∀ {u v M}, Small w u → Small w v → 0 ≤ M → Estimate w (u-v) M →
    Estimate w (T u - T v) (M/2)

def iterate (T : (ℝ → X → E) → ℝ → X → E) (n : ℕ) := T^[n] 0

def solution (T : (ℝ → X → E) → ℝ → X → E) (t : ℝ) (x : X) :=
  atTop.limUnder (fun n => iterate T n t x)

namespace Contraction

variable {w : Window} {T : (ℝ → X → E) → ℝ → X → E}
  {t : ℝ} {x : X} (h : Contraction w T)

omit [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℂ E] in
theorem step (T : (ℝ → X → E) → ℝ → X → E) (n : ℕ) :
    iterate T (n+1) = T (iterate T n) := Function.iterate_succ_apply' _ _ _

include h

theorem small (n : ℕ) : Small w (iterate T n) := by
  induction n with
  | zero => exact ⟨Regular.zero, Estimate.zero (by norm_num)⟩
  | succ n ih => rw [step]; exact h.stable ih

theorem distance (n m : ℕ) :
    Estimate w (iterate T (m+n) - iterate T n) ((1/2:ℝ)^n / 2) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, pow_zero, show iterate T 0 = 0 from rfl, sub_zero]
    exact (h.small _).2
  | succ n ih =>
    rw [← Nat.add_assoc, step, step T n, pow_succ, ← div_eq_mul_one_div]
    exact h.contract (h.small _) (h.small _) (by positivity) ih

theorem two {m n : ℕ} (hm : n ≤ m) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    dist (iterate T m t x) (iterate T n t x) ≤ (1/2:ℝ)^n / 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm,dist_eq_norm_sub]
  exact (h.distance n k).val _ ht _ hx

variable [CompleteSpace E]

theorem converges (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    Tendsto (fun n => iterate T n t x) atTop (𝓝 (solution T t x)) := by
  refine (cauchySeq_of_le_geometric (1/2) (1/2) (by norm_num) ?_).tendsto_limUnder
  intro n
  rw [dist_comm, mul_comm, ← div_eq_mul_one_div]
  exact h.two n.le_succ ht hx

theorem error (n : ℕ) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    dist (solution T t x) (iterate T n t x) ≤ (1/2:ℝ)^n / 2 := by
  apply le_of_tendsto ((h.converges ht hx).dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact h.two hm ht hx

theorem uniform :
    TendstoUniformlyOn (fun n => Function.uncurry (iterate T n)) (Function.uncurry (solution T))
      atTop w.region := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n / 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 2
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn p hp
  exact (h.error n hp.1.1 (show p.2 ∈ w.disk p.1 from hp.2)).trans_lt hn

theorem regular : Regular w (solution T) :=
  Regular.limit (fun n => (h.small n).1) h.uniform

end Contraction

end
end Tidal.Disk
