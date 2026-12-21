import Tidal.Disk.Terminal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {L : ℝ → X → ι → ℂ} {s t : ℝ} {x : X}
  {ε : ℝ → ℝ} {e : X}
  {A : ℝ → X → (ι → ℂ) → ι → ℂ}
  {B : ℝ → X → (ι → ℂ) → (ι → ℂ) →L[ℂ] (ι → ℂ)}
  {u : ℝ → X → ι → ℂ}

variable [DecidableEq ι]

/-- Passing from entrywise control to the induced norm on the polydisk. -/
theorem matrix_bound (B : (ι → ℂ) →L[ℂ] (ι → ℂ)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j, ‖B (Pi.single j 1) i‖ ≤ M) : ‖B‖ ≤ Fintype.card ι * M := by
  apply B.opNorm_le_bound (by positivity)
  intro y
  have he : y = ∑ j, y j • Pi.single j (1:ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  conv_lhs => rw [he, map_sum, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : ι, M * ‖y‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, Pi.smul_apply, norm_smul, mul_comm]
      exact mul_le_mul (h i j) (norm_le_pi_norm _ _) (norm_nonneg _) hM
    _ = _ := by simp [mul_assoc]

/-- Lemma on analytic backward evolution, with entrywise bounds, for
arbitrary finite dimension. The active derivative is in direction `e`. -/
theorem backward_entries [FiniteDimensional ℂ X] (I : Segment S)
    (he : ‖e‖ ≤ 1) (h : Diagonal S L) (ha : Hol S A) (hb : Hol S B)
    (hn : ∀ t ∈ S, 0 ≤ ε t) (hi : IntegrableOn ε S)
    (hm : 512 * ((Fintype.card ι : ℝ) + 1) * (∫ s in S, ε s) ≤ 1)
    (hA : ∀ t ∈ S, ∀ x, ‖x‖ < 1 → ∀ v, ‖v‖ < 1 → ∀ i, ‖A t x v i‖ ≤ ε t)
    (hB : ∀ t ∈ S, ∀ x, ‖x‖ < 1 → ∀ v, ‖v‖ < 1 → ∀ i j,
      ‖B t x v (Pi.single j 1) i‖ ≤ ε t) :
    ∃ u, Terminal S (fun s => (Fintype.card ι + 1 : ℝ) * ε s) e L A B u ∧
      ∀ t ∈ S, ∀ x, ‖x‖ < 1/2 → ‖u t x‖ ≤
        4 * (Fintype.card ι + 1 : ℝ) * remaining S ε t := by
  have hε : Envelope S (fun s => (Fintype.card ι + 1 : ℝ) * ε s) := by
    refine ⟨fun _ ht => mul_nonneg (by positivity) (hn _ ht),hi.const_mul _,?_⟩
    rwa [integral_const_mul, ← mul_assoc]
  suffices hu : ∃ u, Terminal S (fun s => (Fintype.card ι + 1 : ℝ) * ε s) e L A B u by
    obtain ⟨u,hsol⟩ := hu
    refine ⟨u,hsol,fun t ht x hx => ?_⟩
    have hh := hsol.bound t ht x hx
    unfold remaining at *
    rwa [integral_const_mul, ← mul_assoc] at hh
  apply backward I hε he h ha hb
  · intro t ht x hx v hv
    refine ((pi_norm_le_iff_of_nonneg (hn _ ht)).mpr (hA _ ht _ hx _ hv)).trans ?_
    exact le_mul_of_one_le_left (hn _ ht) (by simp)
  · intro t ht x hx v hv
    exact (matrix_bound _ (hn _ ht) (hB _ ht _ hx _ hv)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hn _ ht))

end
end Tidal.Disk
