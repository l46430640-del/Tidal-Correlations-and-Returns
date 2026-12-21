import Tidal.Jets.Stabilize

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {a e : X} {f g h k : X → ℂ} {m n : ℕ}
  {c f₀ : ℕ → X → ℂ} {P : (X → ℂ) → (X → ℂ) → X → ℂ}
  {i j r : ℕ}
  {b : ℕ → X → ℂ}

/-- Use only the last two functions and propagate the recurrence exactly
toward decreasing indices. -/
def reverse (e : X) (m : ℕ) (c b : ℕ → X → ℂ) (i : ℕ) : X → ℂ :=
  if i < m then reverse e m c b (i+2) - D e (c i / reverse e m c b (i+1))
  else b i
termination_by m-i
decreasing_by all_goals omega

theorem reverse_last (hi : m ≤ i) : reverse e m c b i = b i := by
  rw [reverse, if_neg hi.not_gt]

theorem reverse_rule (hi : i < m) :
    reverse e m c b (i+2) = reverse e m c b i + D e (c i / reverse e m c b (i+1)) := by
  conv_rhs => lhs; rw [reverse, if_pos hi]
  abel

/-- Sufficient accuracy of a finite list of approximate profiles. The
residual at step `i` needs only `m+i` Taylor coefficients. -/
structure Approx (e a : X) (m : ℕ) (c b : ℕ → X → ℂ) : Prop where
  localFn : ∀ i, Local a (b i)
  active : ∀ i < m, UnitAt a (b (i+1))
  height : ∀ i < m, UnitAt a (c i)
  residual : ∀ i < m, Same e a (m+i) (D e (c i / b (i+1))) (b (i+2) - b i)

variable [FiniteDimensional ℂ X]

theorem Pass.approx (p : Incoming e a m c f₀) (l : Integrator e a P)
    (hn : 2*m ≤ n+2) : Approx e a m c (pass m c f₀ P (n+1)) := by
  refine ⟨regular p l _, fun _ hi => unit p l hi _, p.height, ?_⟩
  intro i hi
  have h₁ := (stable p l n (i+2)).mono (by omega : m+i ≤ n+1)
  have h₂ := (stable p l n i).mono (by omega : m+i ≤ n+1)
  exact (Same.germ (rule p l hi n)).trans
    (h₁.sub h₂ (regular p l _ _) (regular p l _ _) (regular p l _ _) (regular p l _ _))

theorem Approx.matching (q : Approx e a m c b) (i : ℕ) :
    Local a (reverse e m c b i) ∧ Same e a (m+i) (reverse e m c b i) (b i) := by
  by_cases hi : m ≤ i
  · rw [reverse_last hi]
    exact ⟨q.localFn _, Same.refl _ _ _ _⟩
  have ht := lt_of_not_ge hi
  obtain ⟨h₁,p₁⟩ := q.matching (i+1)
  obtain ⟨h₂,p₂⟩ := q.matching (i+2)
  have hv : UnitAt a (reverse e m c b (i+1)) :=
    ⟨h₁, by rw [p₁.value (by omega)]; exact (q.active i ht).2⟩
  have hd := p₁.ratio (q.height i ht).1 hv (q.active i ht)
  rw [← Nat.add_assoc] at hd
  have hp := hd.lower.trans (q.residual i ht)
  have hg := ((q.height i ht).1.div hv).derivative e
  have hk := (q.localFn (i+2)).sub (q.localFn i)
  have he := (p₂.mono (by omega : m+i ≤ m+(i+2))).sub hp h₂ (q.localFn _) hg hk
  rw [sub_sub_cancel] at he
  rw [reverse.eq_1 e m c b i, if_pos ht]
  exact ⟨h₂.sub hg,he⟩
termination_by m-i
decreasing_by all_goals omega

end
end Tidal.Jets
