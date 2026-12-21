import Tidal.Recover.Expense

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Landing
open Collar hiding cut
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}

theorem price_nonneg (k : ℕ) (hc : 1 ≤ C) : 0 ≤ price k C ∧ 0 ≤ work k C := by
  have hx := expCost_pos k
  unfold price work
  constructor <;> positivity

theorem ceiling (k : ℕ) (hc : 1 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    A+B*A ≤ budget k C*((1+B)*A) ∧
      A+price k C*(A+B*A)+B*(work k C*A)+price k C*(A+B*A) ≤ budget k C*((1+B)*A) := by
  obtain ⟨hp,hw⟩ := price_nonneg k hc
  have hh : 1 ≤ budget k C := by unfold budget; linarith
  constructor
  · rw [← one_add_mul]; exact le_mul_of_one_le_left (by positivity) hh
  · unfold budget
    linarith only [mul_nonneg hb ha,mul_nonneg hw ha]

theorem Low.propagate (hl : Low o κ c θ k C) (ht : o.a ≤ t)
    (h : Quadrature.Solution P g) (hv : Moor.Close o κ θ t k g.v)
    (ha : 0 ≤ clock o κ t)
    (hb : budget k C*((1+(clock o κ t-clock o κ o.a))*exp (-4*clock o κ t)) ≤
      exp (-3*clock o κ t))
    (hi : Control 1 k x (cut (df g o κ θ) (Barrier.start o t)) (exp (-4*clock o κ t)))
    (hj : Control 1 k x (cut (dq g o κ c θ) (Barrier.start o t)) (exp (-4*clock o κ t)))
    (hs : s ∈ Icc (Barrier.start o t) 0) :
    Control 1 k x (cut (df g o κ θ) s) (exp (-3*clock o κ t)) ∧
    Control 1 k x (cut (dq g o κ c θ) s) (exp (-3*clock o κ t)) := by
  rw [show clock o κ t-clock o κ o.a = o.T t-o.T o.a by unfold clock; ring] at hb
  obtain ⟨hf,hq⟩ := ceiling k hl.large (exp_pos (-4*clock o κ t)).le
    (sub_nonneg.mpr (o.T_le le_rfl ht))
  have h₁ := hf.trans hb
  have h₂ := h₁.trans (exp_le_one_iff.mpr (by linarith only [ha]))
  have hf' {z} (hz : z ∈ Icc (Barrier.start o t) 0) := integrate
    (smooth_df h o κ θ) ht hi (df_time h o κ θ)
    (fun _ h₀ => (waves hv ht h₀ x).1) hz
  have hi' := hj.sub (hl.correction (hf' (left_mem_Icc.mpr (hs.1.trans hs.2))) h₂)
  rw [sub_sub_cancel] at hi'
  have hq' := integrate (smooth_defect h o κ c θ) ht hi' (defect_time h o κ c θ)
    (fun _ h₀ => hl.source_bound (hf' h₀) h₂ (waves hv ht h₀ x).1 (waves hv ht h₀ x).2) hs
  have hh := hq'.add (hl.correction (hf' hs) h₂)
  rw [add_sub_cancel] at hh
  exact ⟨(hf' hs).mono h₁,hh.mono (hq.trans hb)⟩

end
end Tidal.Recover
