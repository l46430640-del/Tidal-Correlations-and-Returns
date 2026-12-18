import Mathlib.Analysis.Subadditive
import Tidal.Subsequence.Sensitivity

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! The typical price of making two entire records identical. -/

def expected (n : ℕ) : ℝ := ∫ p, cost n p ∂invariant

theorem normalized (n : ℕ) : (∫ p, share n p ∂invariant) = expected n/n :=
  integral_div _ _

theorem integrable_cost (n : ℕ) : Integrable (cost n) invariant :=
  (integrable_const (n:ℝ)).mono' (measurable_cost _).aestronglyMeasurable
    (.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (cost_range n p).1]
      exact (cost_range n p).2)

theorem preserved (n : ℕ) : MeasurePreserving (moves n n) invariant invariant :=
  (measurePreserving_gaussMap.iterate n).prod (measurePreserving_gaussMap.iterate n)

theorem subadditive : Subadditive expected := by
  intro n k
  have hi := (integrable_cost k).aestronglyMeasurable
  have hm := (preserved n).measurable
  have hj := ((preserved n).integrable_comp hi).mpr (integrable_cost k)
  unfold expected
  apply (integral_mono (integrable_cost (n+k)) ((integrable_cost n).add hj)
    (fun p => appending p n k)).trans
  rw [integral_add' (integrable_cost n) hj,Function.comp_def,
    ← integral_map hm.aemeasurable (f := cost k) (by rwa [(preserved n).map_eq]),
    (preserved n).map_eq]

def price := subadditive.lim

theorem normalized_range (n : ℕ) : expected n/n ∈ Icc (0:ℝ) 1 := by
  rw [← normalized]
  refine ⟨integral_nonneg (fun p => (share_range n p).1),?_⟩
  have hi : Integrable (share n) invariant := (integrable_cost _).div_const _
  simpa using integral_mono hi (integrable_const (1:ℝ)) (fun p => (share_range n p).2)

theorem below : BddBelow (range fun n => expected n/n) :=
  ⟨0,by rintro _ ⟨n,rfl⟩; exact (normalized_range n).1⟩

theorem converges : Tendsto (fun n => expected n/n) atTop (𝓝 price) :=
  subadditive.tendsto_lim below

theorem price_range : price ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto converges (.of_forall normalized_range)

theorem upper {n : ℕ} (hn : n ≠ 0) : price ≤ expected n/n :=
  subadditive.lim_le_div below hn

end
end Tidal.Subsequence
