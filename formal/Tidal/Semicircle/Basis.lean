import Tidal.Semicircle.Blocks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Matrix

section
variable {F : Type} [NormedField F] {c s : F} {m n : Fin 3}

def express (c s : F) (A : Matrix (Fin 3) (Fin 3) F) :=
  Prism.axes c s * A * (Prism.axes c s)ᵀ

theorem preserves (h : Prism.axes c s m n ≠ 0) : block m n := by
  fin_cases m <;> fin_cases n <;> simp [Prism.axes,block] at h ⊢

theorem coefficient (hc : ‖c‖ ≤ 1) (hs : ‖s‖ ≤ 1) (m n : Fin 3) :
    ‖Prism.axes c s m n‖ ≤ 1 := by
  fin_cases m <;> fin_cases n <;> simp [Prism.axes,hc,hs]

theorem rotated {D : Fin 3 → F} {A : Matrix (Fin 3) (Fin 3) F} {L : ℝ}
    (hc : ‖c‖ ≤ 1) (hs : ‖s‖ ≤ 1) (hu : c^2+s^2 = 1)
    (h : ∀ m n, ‖A m n - Prism.back c s D m n‖ ≤ L*error η m n) (m n : Fin 3) :
    ‖express c s A m n - Matrix.diagonal D m n‖ ≤ 9*L*error η m n := by
  let B := A-Prism.back c s D
  have he : express c s B = express c s A-Matrix.diagonal D := by
    unfold express B Prism.back
    rw [Matrix.mul_sub,Matrix.sub_mul,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,(Prism.orthogonal hu).1,Matrix.one_mul,
      Matrix.mul_assoc (Matrix.diagonal D),(Prism.orthogonal hu).1,Matrix.mul_one]
  have h₀ := (norm_nonneg _).trans (h m n)
  rw [← Matrix.sub_apply,← he,express,Matrix.mul_apply]
  refine (norm_sum_le ..).trans (le_trans (b := ∑ _j : Fin 3, ∑ _k : Fin 3, L*error η m n) ?_ ?_)
  · apply Finset.sum_le_sum
    intro j _
    rw [Matrix.mul_apply,Finset.sum_mul,Matrix.transpose_apply]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases hj : Prism.axes c s n j = 0
    · simpa [hj] using h₀
    by_cases hk : Prism.axes c s m k = 0
    · simpa [hk] using h₀
    have hw : error η m n = error η k j := by
      unfold error block
      rw [show m = 0 ↔ k = 0 from preserves hk,show n = 0 ↔ j = 0 from preserves hj]
    rw [norm_mul,norm_mul,hw]
    exact (mul_le_of_le_one_right (by positivity) (coefficient hc hs n j)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (coefficient hc hs m k)).trans (h k j))
  simp
  linarith

end

end
end Tidal.Semicircle
