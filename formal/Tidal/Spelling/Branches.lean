import Tidal.Cluster.Prefixes
import Tidal.Deviation.Bounds
import Tidal.Fresh.Letters
import Tidal.Rival.Edge

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped ENNReal Classical

variable {n : ℕ} {A B : Set ℝ}

theorem compare {α β γ : ℝ≥0∞} (hl : 1/2*α*β ≤ γ) (hu : γ ≤ 2*α*β)
    (ha : α ≠ ∞) (hb : β ≠ ∞) (hc : γ ≠ ∞) :
    γ.toReal ∈ Icc (1/2*α.toReal*β.toReal) (2*α.toReal*β.toReal) := by
  have h₁ := ENNReal.toReal_mono hc hl
  have h₂ := ENNReal.toReal_mono (by finiteness) hu
  simpa only [mem_Icc,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_ofNat] using And.intro h₁ h₂

theorem branch (w : GaussWords n) (hb : MeasurableSet B) :
    phase.real (gaussCylinder w.val ∩ gaussMap^[n] ⁻¹' B) ∈
      Icc (1/2*phase.real (gaussCylinder w.val)*phase.real B)
          (2*phase.real (gaussCylinder w.val)*phase.real B) := by
  have hl := lower_cylinder w B
  have hu := on_cylinder w B
  rw [Measure.map_apply (measurable_gaussMap.iterate _) hb,
    Measure.restrict_apply' (measurableSet_gaussCylinder _),inter_comm,
    Measure.smul_apply,smul_eq_mul] at hl hu
  exact compare hl hu (measure_ne_top _ _) (measure_ne_top _ _) (measure_ne_top _ _)

/-- Distortion stays bounded after an arbitrary selection of cylinders. -/
theorem cloud (A : Set ℝ) (n : ℕ) (hb : MeasurableSet B) :
    phase.real (Cluster.cloud A n ∩ gaussMap^[n] ⁻¹' B) ∈
      Icc (1/2*phase.real (Cluster.cloud A n)*phase.real B)
          (2*phase.real (Cluster.cloud A n)*phase.real B) := by
  let J := Cluster.labels A n
  have hd : J.PairwiseDisjoint (fun w => gaussCylinder w.val) :=
    fun _ _ _ _ h => gaussWords_disjoint n h
  have hd' : J.PairwiseDisjoint (fun w => gaussCylinder w.val ∩ gaussMap^[n] ⁻¹' B) :=
    fun _ _ _ _ h => (gaussWords_disjoint n h).mono inter_subset_left inter_subset_left
  refine compare ?_ ?_ (measure_ne_top _ _) (measure_ne_top _ _) (measure_ne_top _ _)
  all_goals
    unfold Cluster.cloud
    simp only [iUnion_inter]
    rw [measure_biUnion (to_countable J) hd (fun _ _ => measurableSet_gaussCylinder _),
      measure_biUnion (to_countable J) hd' (fun _ _ =>
        (measurableSet_gaussCylinder _).inter (measurable_gaussMap.iterate n hb)),
      ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro w
  · have h := lower_cylinder w.val B
    rwa [Measure.map_apply (measurable_gaussMap.iterate _) hb,
      Measure.restrict_apply' (measurableSet_gaussCylinder _),inter_comm,
      Measure.smul_apply,smul_eq_mul] at h
  have h := on_cylinder w.val B
  rwa [Measure.map_apply (measurable_gaussMap.iterate _) hb,
    Measure.restrict_apply' (measurableSet_gaussCylinder _),inter_comm,
    Measure.smul_apply,smul_eq_mul] at h

theorem three (hb : MeasurableSet B) :
    phase.real B/24 ≤ phase.real (Ioo (1/4:ℝ) (1/3) ∩ gaussMap ⁻¹' B) := by
  let w : GaussWords 1 := ⟨[3],rfl,by simp⟩
  have he : gaussCylinder w.val = Ioo (1/4:ℝ) (1/3) := by
    have hh := gaussCylinder_singleton (⟨3,by decide⟩ : ℕ+)
    norm_num at hh
    exact hh
  have hv := (branch w hb).1
  have hu := cyl_sub w
  rw [he] at hv hu
  have h : phase.real (Ioo (1/4:ℝ) (1/3)) = 1/12 := by
    rw [measureReal_def,phase,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hu,
      volume_Ioo,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [h,Function.iterate_one] at hv
  linarith only [hv]

theorem one (hb : MeasurableSet B) :
    phase.real B/24 ≤ phase.real (Ioo (1/2:ℝ) 1 ∩ gaussMap ⁻¹' B) := by
  let w : GaussWords 1 := ⟨[1],rfl,by simp⟩
  have he : gaussCylinder w.val = Ioo (1/2:ℝ) 1 := by
    have hh := gaussCylinder_singleton (⟨1,by decide⟩ : ℕ+)
    norm_num at hh
    exact hh
  have hv := (branch w hb).1
  have hu := cyl_sub w
  rw [he] at hv hu
  have h : phase.real (Ioo (1/2:ℝ) 1) = 1/2 := by
    rw [measureReal_def,phase,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hu,
      volume_Ioo,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [h,Function.iterate_one] at hv
  linarith only [hv,measureReal_nonneg (μ := phase) (s := B)]

end
end Tidal.Spelling
