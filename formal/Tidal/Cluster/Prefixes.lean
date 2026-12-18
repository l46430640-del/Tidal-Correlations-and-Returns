import Tidal.Cluster.Scale

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

/-- Cylinder covers are measurable even if the protected set is not. -/
def labels (E : Set ℝ) (n : ℕ) := (fun x => word x n) '' E
def cloud (E : Set ℝ) (n : ℕ) := ⋃ w ∈ labels E n, gaussCylinder w.val

variable {E : Set ℝ} {n p : ℕ} {x y : ℝ}

theorem nested (x : ℝ) : Antitone (cyl x) := by
  apply antitone_nat_of_succ_le
  intro k
  apply gaussCylinder_subset_of_prefix
  · apply digitPrefix_positive
  change digitPrefix (digits x) k <+: digitPrefix (digits x) (k+1)
  rw [digitPrefix_add]
  exact List.prefix_append ..

theorem contained (h : Agree n x y) : cyl y (n+1) ⊆ cyl x n := by
  refine (nested y n.le_succ).trans ?_
  rw [cyl,cyl,same_word.mp h]

theorem label_mem (hx : x ∈ E) (n : ℕ) : cyl x n ⊆ cloud E n :=
  fun _ h => mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hx,h⟩

theorem prefix_mem (hy : Point y) :
    y ∈ cloud E n ↔ ∃ x ∈ E, Agree n x y := by
  constructor
  · intro h
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := mem_iUnion₂.mp h
    exact ⟨x,hx,(matchAt hy).mp he⟩
  rintro ⟨x,hx,he⟩
  exact label_mem hx n ((matchAt hy).mpr he)

theorem covers (hE : ∀ x ∈ E, Point x) (n : ℕ) : E ⊆ cloud E n :=
  fun x hx => label_mem hx _ ((hE x hx).mem _)

theorem cloud_mono (he : n ≤ p) : cloud E p ⊆ cloud E n := by
  intro y hy
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := mem_iUnion₂.mp hy
  exact label_mem hx _ (nested x he h)

theorem cloud_sub (E : Set ℝ) (n : ℕ) : cloud E n ⊆ Ioo (0:ℝ) 1 :=
  iUnion₂_subset fun w _ => cyl_sub w

theorem cloud_finite (E : Set ℝ) (n : ℕ) : volume (cloud E n) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (measure_mono (cloud_sub E n))

theorem cloud_meas (E : Set ℝ) (n : ℕ) : MeasurableSet (cloud E n) :=
  MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_gaussCylinder _

theorem real_bound (E : Set ℝ) (n : ℕ) : volume.real (cloud E n) ≤ 1 := by
  have h := measureReal_mono (μ := volume) (cloud_sub E n)
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  simpa using h

/-- If each occupied prefix loses a fraction b, the cover loses at
least b times the outer measure of the protected set. -/
theorem decrease (hE : ∀ x ∈ E, Point x) (he : n ≤ p) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ E, ENNReal.ofReal (b*mesh x n) ≤ volume (cyl x n \ cloud E p)) :
    b*volume.real E ≤ volume.real (cloud E n)-volume.real (cloud E p) := by
  let J := labels E n
  have hs : ENNReal.ofReal b*volume (cloud E n) ≤ volume (cloud E n \ cloud E p) := by
    have hd' : J.PairwiseDisjoint (fun w => gaussCylinder w.val) :=
      fun _ _ _ _ h => gaussWords_disjoint n h
    unfold cloud
    simp only [iUnion_sdiff]
    rw [measure_biUnion (to_countable J) hd' (fun _ _ => measurableSet_gaussCylinder _),
      ← ENNReal.tsum_mul_left]
    have hd : J.PairwiseDisjoint (fun w => gaussCylinder w.val \ cloud E p) :=
      fun i _ j _ hij => (gaussWords_disjoint n hij).mono sdiff_subset sdiff_subset
    change _ ≤ volume (⋃ w ∈ J, gaussCylinder w.val \ cloud E p)
    rw [measure_biUnion (to_countable J) hd (fun _ _ =>
      (measurableSet_gaussCylinder _).diff (cloud_meas ..))]
    apply ENNReal.tsum_le_tsum
    rintro ⟨_,x,hx,rfl⟩
    change ENNReal.ofReal b*volume (cyl x n) ≤ volume (cyl x n \ cloud E p)
    rw [Entropy.length,← ENNReal.ofReal_mul hb]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (len_bounds ..).2 hb)).trans (h x hx)
  have hh := ENNReal.toReal_mono (ne_top_of_le_ne_top (cloud_finite E n)
    (measure_mono sdiff_subset)) hs
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb,← measureReal_def,← measureReal_def,
    measureReal_sdiff (cloud_mono he) (cloud_meas ..) (cloud_finite E n)] at hh
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ := volume) (covers hE n) (cloud_finite E n)) hb).trans hh

end
end Tidal.Cluster
