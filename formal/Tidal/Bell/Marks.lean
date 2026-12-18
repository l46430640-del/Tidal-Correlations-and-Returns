import Tidal.Selection.Borel

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open scoped Classical

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {Z : X × Ici (0:ℝ) → ℂ} {t : X → ℕ → ℝ}

/-- Detect a crossing by projecting closed conditions along a compact
time interval. The strict height threshold uses a countable union. -/
theorem occurs (hz : Continuous Z) (hp : ∀ x i, 0 ≤ t x i)
    (ht : ∀ x (s : Ici (0:ℝ)),
      (Z (x,s)).im = 0 ∧ 1 < (Z (x,s)).re ↔ ∃ i, s.val = t x i) (a b : ℝ) :
    MeasurableSet {x | ∃ i, t x i ∈ Icc a b} := by
  let I := Icc (max a 0) b
  let z : X × I → ℂ := fun y => Z (y.1,⟨y.2.val,(le_max_right ..).trans y.2.property.1⟩)
  have hc : Continuous z := hz.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  let F (r : ℚ) := {y | (z y).im = 0 ∧ (r:ℝ) ≤ (z y).re}
  have hf (r) : IsClosed (F r) := (isClosed_eq (Complex.continuous_im.comp hc)
    continuous_const).inter (isClosed_le continuous_const (Complex.continuous_re.comp hc))
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : {x | ∃ i, t x i ∈ Icc a b} = ⋃ r : {r : ℚ // (1:ℝ) < r}, Prod.fst '' F r := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,h₁,h₂⟩
      have hs := (ht x ⟨_,hp x i⟩).mpr ⟨i,rfl⟩
      obtain ⟨r,h₃,h₄⟩ := exists_rat_btwn hs.2
      exact ⟨⟨r,h₃⟩,⟨x,⟨_,max_le h₁ (hp x i),h₂⟩⟩,⟨hs.1,h₄.le⟩,rfl⟩
    rintro ⟨r,⟨x,⟨s,h₁,h₂⟩⟩,⟨h₃,h₄⟩,rfl⟩
    obtain ⟨i,rfl⟩ := (ht x ⟨s,(le_max_right ..).trans h₁⟩).mp ⟨h₃,r.2.trans_le h₄⟩
    exact ⟨i,(le_max_left ..).trans h₁,h₂⟩
  rw [he]
  exact MeasurableSet.iUnion fun r => (isClosedMap_fst_of_compactSpace _ (hf _)).measurableSet

/-- Measurability of the ordered crossing times requires only joint
continuity of the trace and an exhaustive, increasing enumeration. -/
theorem timings (hz : Continuous Z) (hp : ∀ x i, 0 ≤ t x i)
    (ht : ∀ x (s : Ici (0:ℝ)),
      (Z (x,s)).im = 0 ∧ 1 < (Z (x,s)).re ↔ ∃ i, s.val = t x i)
    (ho : ∀ x, StrictMono (t x)) (n : ℕ) : Measurable (fun x => t x n) := by
  induction n with
  | zero =>
    refine measurable_of_Iic fun b => ?_
    convert occurs hz hp ht 0 b using 1
    ext x
    exact ⟨fun h => ⟨0,hp x _,h⟩,fun ⟨i,_,h⟩ =>
      ((ho x).monotone (Nat.zero_le i)).trans h⟩
  | succ n ih =>
    refine measurable_of_Iic fun b => ?_
    have he : (fun x => t x (n+1)) ⁻¹' Iic b =
        ⋃ r : ℚ, {x | t x n < r} ∩ {x | ∃ i, t x i ∈ Icc (r:ℝ) b} := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro h
        obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn (ho x (Nat.lt_succ_self n))
        exact ⟨r,h₁,n+1,h₂.le,h⟩
      rintro ⟨r,h₁,i,h₂,h₃⟩
      exact ((ho x).monotone ((ho x).lt_iff_lt.mp (lt_of_lt_of_le h₁ h₂))).trans h₃
    rw [he]
    exact MeasurableSet.iUnion fun r =>
      (measurableSet_lt ih measurable_const).inter (occurs hz hp ht _ _)

end
end Tidal.Bell
