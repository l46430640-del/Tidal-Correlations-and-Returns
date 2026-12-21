import Tidal.Bounds.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
open Jets
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {u v : α → ℂ × P → ℂ}
variable {c f : α → ℕ → ℂ × P → ℂ} {m i n : ℕ}

/-- Bounds on the originally prescribed functions and the finitely many
central denominators. The estimates need no uniform lower bound over a
preassigned neighborhood. -/
structure Chain (s : Scale α) (m : ℕ) (c f : α → ℕ → ℂ × P → ℂ) : Prop where
  height : ∀ i < m, Tame s (fun j => c j i)
  height_ne : ∀ i < m, Away s (fun j => c j i 0)
  slopes : ∀ i ≤ m, Tame s (fun j => f j i)
  active : ∀ i < m, Away s (fun j => f j (i+1) 0)
  rule : ∀ i, i+1 < m → ∀ j, f j (i+2) =
    f j i + D (axis P) (c j i / f j (i+1))

variable (q : Chain s m c f)

omit [FiniteDimensional ℂ P] in
theorem Tame.unit_near (hu : Tame s u) (hne : Away s (fun j => u j 0)) :
    ∀ᶠ z in (s.space P).l, UnitAt (0,z.2) (u z.1) :=
  (line_over s P).tends.eventually (hu.localFn.and (hu.apart hne).ne)

namespace Chain

theorem of_forward
    (hM : Tame s u) (hF : Tame s v)
    (hc : ∀ i < m, Tame s (fun j => c j i)) (h₁ : ∀ i < m, Away s (fun j => c j i 0))
    (h₂ : ∀ i < m, Away s (fun j => forward (axis P) (c j) (u j) (v j) (i+1) 0)) :
    Chain s m c (fun j => forward (axis P) (c j) (u j) (v j)) := by
  refine ⟨hc,h₁,?_,h₂,fun _ _ _ => by rw [forward.eq_3]⟩
  intro k hk
  induction k using Nat.twoStepInduction with
  | zero => exact hM
  | one => exact hF
  | more k h₀ h₁ =>
    simp only [forward.eq_3]
    exact (h₀ (by omega)).add
      (((hc k (by omega)).div (h₁ (by omega)) (h₂ k (by omega))).spatial _)

include q

omit [FiniteDimensional ℂ P] in
theorem input :
    ∀ᶠ z in (s.space P).l, Incoming (axis P) (0,z.2) m (c z.1) (f z.1) := by
  have hh : ∀ᶠ z in (s.space P).l, ∀ i < m, UnitAt (0,z.2) (c z.1 i) :=
    (eventually_all_finite (finite_Iio m)).mpr fun i hi =>
      (q.height i hi).unit_near (q.height_ne _ hi)
  have hf : ∀ᶠ z in (s.space P).l, ∀ i < m, UnitAt (0,z.2) (f z.1 (i+1)) :=
    (eventually_all_finite (finite_Iio m)).mpr fun i hi =>
      (q.slopes (i+1) hi).unit_near (q.active _ hi)
  filter_upwards [hh,hf,(line_over s P).tends.eventually (q.slopes 0 (Nat.zero_le m)).localFn]
    with z hz hv h₀
  refine ⟨h₀,hv,hz,fun i hi => ?_⟩
  rw [q.rule i hi, add_sub_cancel_left]

theorem completed :
    ∀ᶠ z in (s.space P).l, Completed (axis P) (0,z.2) m (c z.1) (f z.1)
      (finish (axis P) m (c z.1) (f z.1) extend) :=
  q.input.mono fun z h => complete h (integration z.2)

omit [FiniteDimensional ℂ P] in
theorem centered : ∀ᶠ j in s.l, Incoming (axis P) 0 m (c j) (f j) :=
  Scale.zero_mem q.input

end Chain

end
end Tidal.Bounds
