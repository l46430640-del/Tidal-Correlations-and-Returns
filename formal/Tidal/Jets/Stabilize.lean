import Tidal.Jets.Pass

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {a e : X} {f g h k : X → ℂ} {m n : ℕ}
  {c f₀ : ℕ → X → ℂ} {P : (X → ℂ) → (X → ℂ) → X → ℂ}
  {i j r : ℕ} [FiniteDimensional ℂ X]

/-- Matching one more derivative of a slope requires only the central
value and a match of the differentiated reciprocal. -/
theorem Same.recover (hh : UnitAt a h) (hf : UnitAt a f) (hg : UnitAt a g)
    (he : f a = g a) (hp : Same e a n (D e (h/f)) (D e (h/g))) :
    Same e a (n+1) f g := by
  have hq : Same e a (n+1) (h/f) (h/g) :=
    lift (by simp [he]) hp
  apply (hq.ratio hh.1 (hh.div hf) (hh.div hg)).congr
  · filter_upwards [hh.near] with y hy
    simp only [Pi.div_apply]
    field_simp
  · filter_upwards [hh.near] with y hy
    simp only [Pi.div_apply]
    field_simp

namespace Pass

variable (p : Incoming e a m c f₀) (l : Integrator e a P)
include p l

/-- Every pass stabilizes one more order, simultaneously at all sites. -/
theorem stable (n i : ℕ) :
    Same e a (n+1) (pass m c f₀ P n i) (pass m c f₀ P (n+1) i) := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i ≤ m
    · exact Same.lift ((value p l hi _).trans (value p l hi _).symm) (Same.empty _ _ _ _)
    · cases i with
      | zero => omega
      | succ i =>
        simp only [pass, if_neg hi, if_neg (by omega : ¬i < m)]
        exact Same.refl _ _ _ _
  | succ n ih =>
    cases i with
    | zero => rw [first,first]; exact Same.refl _ _ _ _
    | succ i =>
      by_cases hi : i < m
      · apply Same.recover (p.height i hi) (unit p l hi _) (unit p l hi _)
          ((value p l hi _).trans (value p l hi _).symm)
        exact ((ih (i+2)).sub (ih i) (regular p l _ _) (regular p l _ _)
          (regular p l _ _) (regular p l _ _)).congr (rule p l hi _) (rule p l hi _)
      · simp only [pass, if_neg hi]
        exact Same.refl _ _ _ _

/-- The effect of imposing the zero final slope can reach one neighbor
per derivative. In particular it cannot change the required incoming jet. -/
theorem preserves (n : ℕ) (hi : i ≤ m) (hr : r + i ≤ m + 1) :
    Same e a r (pass m c f₀ P n i) (f₀ i) := by
  induction n generalizing r i with
  | zero => rw [initial hi]; exact Same.refl _ _ _ _
  | succ n ih =>
    cases i with
    | zero => rw [first]; exact Same.refl _ _ _ _
    | succ i =>
      cases r with
      | zero => exact Same.empty _ _ _ _
      | succ r =>
        apply Same.recover (p.height i hi) (unit p l hi _) (p.active _ hi) (value p l hi _)
        by_cases h : i+1 < m
        · have h₁ := ih (i := i+2) (r := r) (by omega) (by omega)
          have h₂ := ih (i := i) (r := r) (by omega) (by omega)
          exact (h₁.sub h₂ (regular p l _ _) (p.regular (by omega))
            (regular p l _ _) (p.regular (by omega))).congr (rule p l hi _) (p.rule _ h)
        · have hz : r = 0 := by omega
          rw [hz]
          exact Same.empty _ _ _ _

end Pass

end
end Tidal.Jets
