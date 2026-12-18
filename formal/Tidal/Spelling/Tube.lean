import Tidal.Spelling.Pool

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy
open scoped ENNReal Classical

variable {ι : Type} [Countable ι] {E : ι → Set ℝ}
    {b r : ℝ}

private def vacant (E : ι → Set ℝ) (i : ι) (a x : ℝ) :=
  0 ≤ a ∧ ∀ j, i ≠ j → ∀ y ∈ E j, y ≤ x → y ≤ a

private def tube (E : ι → Set ℝ) (i : ι) : Set ℝ :=
  ⋃ x ∈ E i, ⋃ a, ⋃ _ : vacant E i a x, Ioo a x

/-- The length reserved for a group is the union of the intervals
ending at its own steps, stopping at any earlier step of another group. -/
def CoversLength (E : ι → Set ℝ) (i : ι) (L : ℝ) :=
  ∀ t ∈ E i, ∀ a : ℝ, 0 ≤ a → (∀ j, i ≠ j → ∀ u ∈ E j, u ≤ t → u ≤ a) → t-a ≤ L

theorem tube_bound (hr : 0 < r) (hb : 0 ≤ b) (hp : ∀ i x, x ∈ E i → x < r)
    (hd : ∀ i L, 0 ≤ L → CoversLength E i L → volume (E i) ≤ ENNReal.ofReal (b*L)) :
    volume (⋃ i, E i) ≤ ENNReal.ofReal (b*r) := by
  let U (i) := tube E i
  have hu (i) : MeasurableSet (U i) :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_Ioo).measurableSet
  have hu' : (⋃ i, U i) ⊆ Ioo 0 r := by
    intro t h
    obtain ⟨i,h⟩ := mem_iUnion.mp h
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp h
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp h
    exact ⟨ha.1.trans_lt h.1,h.2.trans (hp i x hx)⟩
  have he : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hi hj
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hi
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp h
    obtain ⟨y,hy,g⟩ := mem_iUnion₂.mp hj
    obtain ⟨c,hc,g⟩ := mem_iUnion₂.mp g
    rcases le_total x y with h'|h'
    · exact g.1.not_ge (h.2.le.trans (hc.2 _ hij.symm x hx h'))
    exact h.1.not_ge (g.2.le.trans (ha.2 _ hij y hy h'))
  have hU : ∑' i, volume (U i) ≤ ENNReal.ofReal r := by
    rw [← measure_iUnion he hu]
    simpa only [Real.volume_Ioo,sub_zero] using measure_mono (μ := volume) hu'
  have hi (i) : volume (E i) ≤ ENNReal.ofReal b * volume (U i) := by
    have hn : volume (U i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((show volume (U i) ≤ ∑' j, volume (U j) from ENNReal.le_tsum i).trans hU)
    have hl : 0 ≤ volume.real (U i) := measureReal_nonneg
    rw [← ENNReal.ofReal_toReal hn,← ENNReal.ofReal_mul hb]
    apply hd i _ hl
    intro x hx a ha he
    have hi : Ioo a x ⊆ U i := fun _ ht =>
      mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨_,⟨ha,he⟩,ht⟩⟩
    have h' := measure_mono (μ := volume) hi
    rw [Real.volume_Ioo] at h'
    exact ENNReal.ofReal_le_iff_le_toReal hn |>.mp h'
  refine (measure_iUnion_le E).trans ((ENNReal.tsum_le_tsum hi).trans ?_)
  rw [ENNReal.tsum_mul_left,ENNReal.ofReal_mul' hr.le]
  exact mul_le_mul_right hU _

end
end Tidal.Spelling
