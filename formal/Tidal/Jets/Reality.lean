import Tidal.Jets.Real

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {f g : ℂ × P → ℂ} {p : P} {x : ℂ × P} {r t : ℝ}
  {R : Set P} {c h : ℕ → ℂ × P → ℂ} {m i : ℕ}

theorem forward_real (hf : RealOn R f) (hg : RealOn R g) (hc : ∀ i < m, RealOn R (c i))
    (hi : i ≤ m) : RealOn R (forward (axis P) c f g i) := by
  induction i using Nat.twoStepInduction with
  | zero => exact hf
  | one => exact hg
  | more i h₀ h₁ =>
    rw [forward.eq_3]
    exact (h₀ (by omega)).add (((hc _ (by omega)).div (h₁ (by omega))).spatial)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem pass_real (hf : ∀ k ≤ m, RealOn R (h k)) (hc : ∀ i < m, RealOn R (c i))
    (n i : ℕ) : RealOn R (pass m c h extend n i) := by
  induction n generalizing i with
  | zero =>
    rw [pass]
    split
    · exact hf _ (by assumption)
    · exact .zero R
  | succ n ih =>
    cases i with
    | zero => rw [Pass.first]; exact hf _ (Nat.zero_le _)
    | succ i =>
      rw [pass]
      split
      next hi =>
        exact (hc _ hi).div (((hc _ hi).div (hf _ hi)).extend ((ih _).sub (ih _)))
      · exact .zero R

theorem reverse_real (hf : ∀ k, RealOn R (h k)) (hc : ∀ i < m, RealOn R (c i))
    (i : ℕ) : RealOn R (reverse (axis P) m c h i) := by
  rw [reverse]
  split
  next hi =>
    exact (reverse_real hf hc (i+2)).sub (((hc _ hi).div (reverse_real hf hc (i+1))).spatial)
  · exact hf _
termination_by m-i
decreasing_by all_goals omega

theorem prescribe_real (hf : RealOn R f) (hg : RealOn R g) (hc : ∀ i < m, RealOn R (c i))
    (i : ℕ) : RealOn R (prescribe m c f g i) :=
  reverse_real (pass_real (fun _ hi => forward_real hf hg hc hi) hc _) hc i

end
end Tidal.Jets
