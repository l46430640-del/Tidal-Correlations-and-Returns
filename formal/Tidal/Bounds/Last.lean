import Tidal.Bounds.Chain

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

namespace Chain
variable (q : Chain s m c f)
include q

theorem pass_bound (n i : ℕ) : Tame s (fun j => pass m (c j) (f j) extend n i) := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i ≤ m
    · simp only [Pass.initial hi]; exact q.slopes i hi
    · simp only [pass,if_neg hi]; exact Tame.const s 0
  | succ n ih =>
    cases i with
    | zero => simp only [Pass.first]; exact q.slopes 0 (Nat.zero_le m)
    | succ i =>
      by_cases hi : i < m
      · simp only [Pass.update hi]
        have hC := q.height i hi
        have hF := q.slopes (i+1) hi
        have hV := (hC.div hF (q.active _ hi)).extend ((ih (i+2)).sub (ih i))
        apply hC.div hV
        exact ((q.height_ne i hi).div hF.central (q.active _ hi).ne).congr
          (.of_forall fun j => (Jets.center (c j i / f j (i+1))
            (pass m (c j) (f j) extend n (i+2) - pass m (c j) (f j) extend n i) (0:P)).symm)
      · simp only [pass.eq_3,if_neg hi]; exact Tame.const s 0

theorem active_center (hi : i < m) :
    Away s (fun j => finish (axis P) m (c j) (f j) extend (i+1) 0) :=
  (q.active _ hi).congr ((Scale.zero_mem q.completed).mono fun _ hj => (hj.central hi).symm)

theorem finish_bound (i : ℕ) :
    Tame s (fun j => finish (axis P) m (c j) (f j) extend i) := by
  by_cases hi : m ≤ i
  · unfold finish
    simp only [reverse_last hi]
    exact q.pass_bound _ _
  · have he : (fun j => finish (axis P) m (c j) (f j) extend i) =
        (fun j => finish (axis P) m (c j) (f j) extend (i+2) -
          D (axis P) (c j i / finish (axis P) m (c j) (f j) extend (i+1))) := by
      funext j
      unfold finish
      rw [Jets.reverse.eq_1 _ _ _ _ i, if_pos (lt_of_not_ge hi)]
    rw [he]
    have h := lt_of_not_ge hi
    exact (finish_bound (i+2)).sub
      (((q.height i h).div (finish_bound (i+1)) (q.active_center h)).spatial _)
termination_by m-i
decreasing_by all_goals omega

end Chain

/-- One finite prescription works jointly in the parameters. The disk,
lower bounds and all fixed-order derivative estimates cost only powers
of the original scale. -/
theorem controlled_prescription
    (hM : Tame s u) (hF : Tame s v)
    (hc : ∀ i < m, Tame s (fun j => c j i)) (h₁ : ∀ i < m, Away s (fun j => c j i 0))
    (h₂ : ∀ i < m, Away s (fun j => forward (axis P) (c j) (u j) (v j) (i+1) 0)) :
    (∀ᶠ z in (s.space P).l, Completed (axis P) (0,z.2) m (c z.1)
      (forward (axis P) (c z.1) (u z.1) (v z.1))
      (prescribe m (c z.1) (u z.1) (v z.1))) ∧
    (∀ i, Tame s (fun j => prescribe m (c j) (u j) (v j) i)) ∧
    (∀ i < m, Away (s.space (ℂ × P)) (fun z =>
      prescribe m (c z.1) (u z.1) (v z.1) (i+1) z.2)) ∧
    ∀ i n, Tame s (fun j => (D (axis P))^[n] (prescribe m (c j) (u j) (v j) i)) := by
  have q := Chain.of_forward hM hF hc h₁ h₂
  exact ⟨q.completed, q.finish_bound, fun i hi =>
    (q.finish_bound _).apart (q.active_center hi), fun i n => (q.finish_bound i).iterate _ n⟩

end
end Tidal.Bounds
