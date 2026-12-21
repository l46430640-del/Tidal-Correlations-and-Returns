import Tidal.Jets.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {a e : X} {f g h k : X → ℂ} {m n : ℕ} {c : ℕ → X → ℂ} {i : ℕ}

/-- Propagate the incoming pair forward up to the last nonzero slope. -/
def forward (e : X) (c : ℕ → X → ℂ) (M F : X → ℂ) : ℕ → X → ℂ
  | 0 => M
  | 1 => F
  | i+2 => forward e c M F i + D e (c i / forward e c M F (i+1))

theorem forward_local [FiniteDimensional ℂ X] (hf : Local a f) (hg : Local a g)
    (hc : ∀ i < m, Local a (c i)) (hu : ∀ i < m, forward e c f g (i+1) a ≠ 0)
    (hi : i ≤ m) : Local a (forward e c f g i) := by
  induction i using Nat.twoStepInduction with
  | zero => exact hf
  | one => exact hg
  | more i h₀ h₁ =>
    rw [forward]
    exact (h₀ (by omega)).add (((hc i (by omega)).div
      ⟨h₁ (by omega),hu i (by omega)⟩).derivative e)

theorem incoming [FiniteDimensional ℂ X] (hf : Local a f) (hg : Local a g)
    (hc : ∀ i < m, UnitAt a (c i)) (hu : ∀ i < m, forward e c f g (i+1) a ≠ 0) :
    Incoming e a m c (forward e c f g) := by
  refine ⟨hf, fun j hj => ⟨forward_local hf hg (fun k hk => (hc k hk).1) hu hj,
    hu j hj⟩, hc, ?_⟩
  intro j _
  rw [forward.eq_3,add_sub_cancel_left]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

def prescribe (m : ℕ) (c : ℕ → ℂ × P → ℂ) (M F : ℂ × P → ℂ) :=
  finish (axis P) m c (forward (axis P) c M F) extend

theorem prescription {c : ℕ → ℂ × P → ℂ} {M F : ℂ × P → ℂ} {p : P}
    (hM : Local (0,p) M) (hF : Local (0,p) F)
    (hc : ∀ i < m, UnitAt (0,p) (c i))
    (hu : ∀ i < m, forward (axis P) c M F (i+1) (0,p) ≠ 0) :
    Completed (axis P) (0,p) m c (forward (axis P) c M F) (prescribe m c M F) :=
  complete (incoming hM hF hc hu) (integration p)

end
end Tidal.Jets
