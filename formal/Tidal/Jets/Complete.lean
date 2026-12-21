import Tidal.Jets.Reverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {a e : X} {f g h k : X → ℂ} {m n : ℕ}
  {c f₀ : ℕ → X → ℂ} {P : (X → ℂ) → (X → ℂ) → X → ℂ}
  {i j r : ℕ}
  {b : ℕ → X → ℂ}

structure Completed (e a : X) (m : ℕ) (c f b : ℕ → X → ℂ) : Prop where
  localFn : ∀ i, Local a (b i)
  active : ∀ i < m, UnitAt a (b (i+1))
  zero : b (m+1) = 0
  rule : ∀ i < m, b (i+2) = b i + D e (c i / b (i+1))
  initial : Same e a m (b 0) (f 0)
  jets : ∀ i < m, Same e a (m-i) (b (i+1)) (f (i+1))

/-- A choice that is independent of the center, hence valid for all the
nearby parameters in the same analytic family. -/
def finish (e : X) (m : ℕ) (c f : ℕ → X → ℂ)
    (P : (X → ℂ) → (X → ℂ) → X → ℂ) :=
  reverse e m c (pass m c f P (2*m-2+1))

theorem Completed.central (hp : Completed e a m c f₀ b) (hi : i < m) :
    b (i+1) a = f₀ (i+1) a := (hp.jets _ hi).value (by omega)

theorem Completed.other (hp : Completed e a m c f₀ b) (hm : 0 < m) :
    Same e a m (b 1) (f₀ 1) := hp.jets 0 hm

/-- The two incoming jets are preserved through order `m-1` and the next
outgoing slope vanishes identically. -/
theorem complete [FiniteDimensional ℂ X] (p : Incoming e a m c f₀)
    (l : Integrator e a P) : Completed e a m c f₀ (finish e m c f₀ P) := by
  have q := Pass.approx p l (by omega : 2*m ≤ 2*m-2+2)
  unfold finish
  refine ⟨fun i => (q.matching i).1, ?_, ?_, fun _ hi => reverse_rule hi, ?_, ?_⟩
  · intro i hi
    have hv := q.matching (i+1)
    exact ⟨hv.1, by rw [hv.2.value (by omega)]; exact (q.active _ hi).2⟩
  · rw [reverse_last (Nat.le_succ _), Pass.last]
  · have hv := (q.matching 0).2
    rw [Pass.first] at hv
    exact hv
  · intro i hi
    refine ((q.matching (i+1)).2.mono (by omega : m-i ≤ m+(i+1))).trans ?_
    exact Pass.preserves p l _ hi (by omega)

end
end Tidal.Jets
