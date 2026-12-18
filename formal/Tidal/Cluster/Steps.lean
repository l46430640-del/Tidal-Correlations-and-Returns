import Tidal.Rival.Steps
import Tidal.Scale.Supply

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

def Abundant (D : Set ℝ) (q : ℕ) (d r : ℝ) :=
  (∃ ε ∈ D, ε ∈ Ioo (r/2) r) ∧
  volume (Ioo 0 r ∩ Dᶜ) ≤ ENNReal.ofReal (d*r/2/(q+1:ℝ))

variable {E : Set ℝ} {D : ℝ → Set ℝ} {d U : ℝ} {q : ℕ}

theorem restrict (hp : 0 < volume E) (hu : ∀ l ∈ E, RightFull (D l))
    (hd : 0 < d) (q : ℕ) :
    ∃ H ⊆ E, 0 < volume H ∧ ∃ t > 0, ∀ l ∈ H, ∀ r ∈ Ioo (0:ℝ) t,
      Abundant (D l) q d r := by
  refine Rival.freeze hp fun l hl => ?_
  filter_upwards [self_mem_nhdsWithin,Streak.full_band (hu l hl),
    (hu l hl).eventually_le_const (by positivity : 0 < d/2/(q+1:ℝ))] with r hr hh ht
  have hp : 0 < r := hr
  refine ⟨hh,?_⟩
  have hf : volume (Ioo 0 r ∩ (D l)ᶜ) ≠ ∞ := ne_top_of_le_ne_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
  rw [← ENNReal.ofReal_toReal hf]
  exact ENNReal.ofReal_le_ofReal (((div_le_iff₀ hp).mp ht).trans_eq (by ring))

def missing (U : ℝ) (D : Fin (q+1) → Set ℝ) :=
  ⋃ j ∈ (Finset.univ : Finset (Fin (q+1))), Ioo 0 (2*U) ∩ (D j)ᶜ

theorem miss {D : Fin (q+1) → Set ℝ} (hd : 0 < d) (hu : 0 < U)
    (h : ∀ j, Abundant (D j) q d (2*U)) :
    volume (missing U D) ≤ ENNReal.ofReal (d*U) := by
  refine (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum fun i _ =>
    (h i).2).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  field_simp
  exact le_rfl

end
end Tidal.Cluster
