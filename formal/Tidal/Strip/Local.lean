import Tidal.Strip.At

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Disk
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {t r : ℝ} {e x : X} {R : Submodule ℝ X}
  {F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ} {L : ℝ → X → ι → ℂ}
  {ε : ℝ → ℝ} {u : ℝ → X → ι → ℂ}
variable [DecidableEq ι]

structure Coefficients (S : Set ℝ) (r : ℝ) (R : Submodule ℝ X)
    (L : ℝ → X → ι → ℂ) (F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ)
    (ε : ℝ → ℝ) : Prop where
  diag : ∀ t ∈ S, ∀ x, ‖x‖ < r → ∀ i,
    RegularAt S R t x (fun s y => L s y i) ∧ 0 ≤ (L t x i).re
  affine : ∀ t ∈ S, ∀ z, ‖z‖ < r → LinearJet (F t z)
  source : ∀ t ∈ S, ∀ z, ‖z‖ < r → ∀ j, ∀ i,
    RegularAt S (R.prod (realVec ι)) t z (fun s y => F s y (probe j) i)
  size : ∀ t ∈ S, ∀ z, ‖z‖ < r → ∀ j, ‖F t z (probe j)‖ ≤ r * ε t

namespace Coefficients
variable (h : Coefficients S r R L F ε)
include h

theorem diagonal (hr : 0 < r) : Diagonal S (shrinkL r L) := by
  constructor
  · intro i z hz
    exact ((h.diag _ hz.1 _ (within_unit hr hz.2) i).1.dilate.joint).mono
      (prod_mono Subset.rfl (subset_univ _))
  · exact fun _ _ ht _ hx => (h.diag _ ht _ (within_unit hr hx) _).1.dilate.diff
  · exact fun _ _ ht _ hx => (h.diag _ ht _ (within_unit hr hx) _).2

theorem tests (hr : 0 < r) : Tests S R (shrinkF r F) ε := by
  have hA : ∀ t ∈ S, ∀ z ∈ ball 0 1, ∀ j, ∀ i,
      RegularAt S (R.prod (realVec ι)) t z (fun s y => shrinkF r F s y (probe j) i) :=
    fun _ ht _ hz j i => (h.source _ ht _ (within_unit hr hz) j i).dilate.scale r⁻¹
  constructor
  · exact fun _ ht _ hz => linear_real_scale (h.affine _ ht _ (within_unit hr hz)) _
  · intro j
    constructor
    · intro z hz
      apply continuousWithinAt_pi.mpr
      intro i
      exact (hA _ hz.1 _ hz.2 j i).joint.mono (prod_mono Subset.rfl (subset_univ _))
    · exact fun _ ht _ hz => differentiableAt_pi.mpr fun i => (hA _ ht _ hz j i).diff
  · intro j t ht z hz
    unfold shrinkF
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr]
    exact h.size _ ht _ (within_unit hr hz) _
  · exact fun j _ ht _ hz hzr i => (hA _ ht _ hz j i).real hzr

theorem solve [FiniteDimensional ℂ X] (I : Segment S) (he : ‖e‖ ≤ 1) (he' : e ∈ R)
    (hr : 0 < r) (hr' : r ≤ 1) (hn : ∀ t ∈ S, 0 ≤ ε t)
    (b : Envelope S (fun t => factor ι * ε t)) :
    ∃ u, Solution S (r/2) R e L F (fun t => factor ι * ε t) u := by
  obtain ⟨u,hu⟩ := solve_unit I he he' (h.diagonal hr)
    (fun _ ht _ hx hxr i => (h.diag _ ht _ (within_unit hr hx) i).1.real
      (R.smul_mem _ hxr)) (h.tests hr) hn b
  exact ⟨_,hu.restore hr hr'⟩

end Coefficients

end
end Tidal.Strip
