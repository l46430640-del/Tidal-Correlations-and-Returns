import Tidal.Returns.Growth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

def limitH (x : State) (B : ℝ) := weighted x / exp (2*B)
def cost (x : State) (B : ℝ) := 2*limitH x B + limitH x B^2 + exp (-B)^2
def radius (x : State) (B : ℝ) := cost x B * ((x 0-B)/n x)

theorem limit_pos (x : State) (B : ℝ) : 0 < limitH x B :=
  div_pos (mul_pos (exp_pos _) (hpos _)) (exp_pos _)

theorem cost_pos (x : State) (B : ℝ) : 0 < cost x B := by
  have := limit_pos x B
  unfold cost
  positivity

theorem energy_bound (hf : ODE.Arc field y t f) (ht : 0 ≤ t)
    (hb : B ≤ y 0) : h y ≤ limitH (f t) B := by
  rw [limitH,le_div_iff₀ (exp_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith : 2*B ≤ 2*y 0))
    (hpos y).le).trans (segment hf ht).2.2.1

theorem enclosure (hf : ODE.Arc field y t f) (ht : 0 ≤ t) (hb : B ≤ y 0) :
    y ∈ closedBall (f t) (radius (f t) B) := by
  have hh := energy_bound hf ht hb
  have hr : R y ≤ exp (-B) := exp_le_exp.mpr (neg_le_neg hb)
  have hc (u : ℝ) (hu : u ∈ Icc 0 t) : ‖deriv f u‖ ≤ cost (f t) B := by
    have h₁ : h (f u) ≤ h y := by
      rw [← hf.init]
      refine decreases (f := h ∘ f) hu.1 fun s hs =>
        ⟨_,(radial (hf.trace s (Icc_subset_Icc_right hu.2 hs))).dH,?_⟩
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) two_pos.le
    have h₂ : R (f u) ≤ R y := exp_le_exp.mpr (neg_le_neg (by
      have := (segment (hf.restrict hu.2) hu.1).2.2.2
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le hu.1)) this))
    rw [(hf.trace u hu).deriv]
    refine (field_bound _).trans ?_
    have h₁' := h₁.trans hh
    have h₂' := h₂.trans hr
    unfold cost
    gcongr
    · exact (hpos _).le
    · exact (exp_pos _).le
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hf.trace s hs).differentiableAt) hc (convex_Icc ..)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [hf.init,sub_zero,Real.norm_of_nonneg ht] at hd
  rw [mem_closedBall,dist_comm,dist_eq_norm,radius]
  exact hd.trans (mul_le_mul_of_nonneg_left (by
    rw [le_div_iff₀ (show 0 < n (f t) from exp_pos _)]
    linarith only [hb,(segment hf ht).2.2.2]) (cost_pos ..).le)

end
end Tidal.Returns
