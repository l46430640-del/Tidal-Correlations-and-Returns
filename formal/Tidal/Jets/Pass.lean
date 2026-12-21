import Tidal.Jets.Same

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {a e : X} {f g h k : X → ℂ} {m n : ℕ}
  {c f₀ : ℕ → X → ℂ} {P : (X → ℂ) → (X → ℂ) → X → ℂ}
  {i j r : ℕ}

/-- `P f g` keeps the central value of `f` and has spatial derivative `g`. -/
structure Integrator (e a : X) (P : (X → ℂ) → (X → ℂ) → X → ℂ) : Prop where
  value : ∀ f g, P f g a = f a
  localFn : ∀ {f g}, Local a f → Local a g → Local a (P f g)
  derivative : ∀ {f g}, Local a f → Local a g → D e (P f g) =ᶠ[𝓝 a] g

/-- Index `i+1` denotes the active slope at reflection `i`. Index zero
denotes the other incoming slope. The last outgoing slope is still free. -/
structure Incoming (e a : X) (m : ℕ) (c f : ℕ → X → ℂ) : Prop where
  first : Local a (f 0)
  active : ∀ i < m, UnitAt a (f (i+1))
  height : ∀ i < m, UnitAt a (c i)
  rule : ∀ i, i+1 < m → D e (c i / f (i+1)) =ᶠ[𝓝 a] f (i+2) - f i

theorem Incoming.regular (p : Incoming e a m c f₀) (hi : i ≤ m) : Local a (f₀ i) := by
  cases i with
  | zero => exact p.first
  | succ i => exact (p.active i hi).1

/-- A finite number of simultaneous integrations gives the required
jets of all intermediate slopes. No spatial ODE needs to be solved. -/
def pass (m : ℕ) (c f : ℕ → X → ℂ) (P : (X → ℂ) → (X → ℂ) → X → ℂ) :
    ℕ → ℕ → X → ℂ
  | 0, k => if k ≤ m then f k else 0
  | _+1, 0 => f 0
  | n+1, i+1 =>
    if i < m then c i / P (c i / f (i+1))
      (pass m c f P n (i+2) - pass m c f P n i)
    else 0

namespace Pass

section Pure
omit [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem initial (hi : i ≤ m) : pass m c f₀ P 0 i = f₀ i := by rw [pass, if_pos hi]

theorem first (n : ℕ) : pass m c f₀ P n 0 = f₀ 0 := by
  cases n
  · exact initial (Nat.zero_le _)
  · rfl

theorem last (n : ℕ) : pass m c f₀ P n (m+1) = 0 := by
  cases n <;> simp [pass]

theorem update (hi : i < m) (n : ℕ) :
    pass m c f₀ P (n+1) (i+1) =
      c i / P (c i / f₀ (i+1)) (pass m c f₀ P n (i+2) - pass m c f₀ P n i) := by
  rw [pass, if_pos hi]

end Pure

variable (p : Incoming e a m c f₀) (l : Integrator e a P)
include p l

theorem value (hi : i ≤ m) (n : ℕ) : pass m c f₀ P n i a = f₀ i a := by
  rcases i with _|i
  · rw [first]
  rcases n with _|n
  · rw [initial hi]
  rw [update hi, Pi.div_apply, l.value, Pi.div_apply]
  have hc := (p.height i hi).2
  field_simp

theorem regular (n : ℕ) (i : ℕ) : Local a (pass m c f₀ P n i) := by
  induction n generalizing i with
  | zero =>
    rw [pass]
    split
    · exact p.regular (by assumption)
    · exact Local.const _ 0
  | succ n ih =>
    cases i with
    | zero => rw [first]; exact p.first
    | succ i =>
      rw [pass]
      split
      next hi =>
        have h := (p.height i hi).div (p.active i hi)
        apply (p.height i hi).1.div
        exact ⟨l.localFn h.1 ((ih _).sub (ih _)),by rw [l.value]; exact h.2⟩
      · exact Local.const _ 0

theorem unit (hi : i < m) (n : ℕ) : UnitAt a (pass m c f₀ P n (i+1)) :=
  ⟨regular p l n _, by rw [value p l hi n]; exact (p.active _ hi).2⟩

theorem rule (hi : i < m) (n : ℕ) :
    D e (c i / pass m c f₀ P (n+1) (i+1)) =ᶠ[𝓝 a]
      pass m c f₀ P n (i+2) - pass m c f₀ P n i := by
  rw [update hi]
  refine (D_congr _ ?_).trans (l.derivative
    ((p.height _ hi).div (p.active _ hi)).1
    ((regular p l n _).sub (regular p l n _)))
  filter_upwards [(p.height i hi).near] with y hy
  simp only [Pi.div_apply]
  field_simp

end Pass

end
end Tidal.Jets
