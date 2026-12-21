import Tidal.Prism.Diagonal
import Tidal.Expansion.Match

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

def Matched (A : Three) (D : Fin 3 → ℝ) (ε : ℝ) :=
  ∃ h : A.IsHermitian, ∃ σ : Equiv.Perm (Fin 3), ∀ i, |h.eigenvalues (σ i) - D i| ≤ ε

theorem fit {A : Three} {D : Fin 3 → ℝ} {s : ℝ} (h : A.IsHermitian)
    (hu : c^2+s^2 = 1) (he : ∀ i j, |A i j - back c s D i j| ≤ ε) :
    Matched A D (3*ε) := by
  obtain ⟨σ,hσ⟩ := compareEigenvalues h (orthogonal hu).1 (orthogonal hu).2 D
  have hε := (abs_nonneg _).trans (he 0 0)
  have ht : ∑ i, ∑ j, (A i j - back c s D i j)^2 ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ε^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact sq_le_sq.mpr ((he i j).trans (le_abs_self _))
  refine ⟨h,σ,fun i => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [sq_abs]
  refine (Finset.single_le_sum (f := fun i => (h.eigenvalues (σ i)-D i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans (hσ.trans (ht.trans ?_))
  simp
  linarith

def indices (N y : ℝ) : Fin 3 → ℝ := (1-y)⁻¹ • triple N y

theorem rescale (c s N y : ℝ) :
    back c s (indices N y) = (1-y)⁻¹ • back c s (triple N y) := by
  rw [back,indices,Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem hermitian (v : State) : (rate v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end
end Tidal.Prism
