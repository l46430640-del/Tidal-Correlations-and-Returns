import Tidal.Deviation.Tail

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical ENNReal

/-! In every positive set of phases there are two records with any
prescribed finite substitutions between identical past and future. -/

def Legal (w : List ℕ) := ∀ i ∈ w, 1 ≤ i

def graft (w p : List ℕ) (x : ℝ) := gaussWord w (gaussWord p x)

def Twins (p q : List ℕ) (x y : ℝ) :=
  ∃ w : List ℕ, Legal w ∧ ∃ z ∈ Ioo (0:ℝ) 1, x = graft w p z ∧ y = graft w q z

variable {A : Set ℝ} {p q : List ℕ}

theorem graft_meas (w p : List ℕ) : MeasurableEmbedding (graft w p) :=
  (measurableEmbedding_gaussWord _).comp (measurableEmbedding_gaussWord _)

theorem cylinder_positive (hp : Legal p) : 0 < volume (gaussCylinder p) := by
  obtain ⟨a,ha⟩ := exists_digitPrefix p hp
  have he := volume_gaussCylinder_prefix a p.length
  rw [ha] at he
  exact he.symm ▸ ENNReal.ofReal_pos.mpr (gaussPrefixLength_pos a _)

def omitted (A : Set ℝ) (w p : List ℕ) :=
  Ioo (0:ℝ) 1 ∩ graft w p ⁻¹' Aᶜ

theorem either_large (h : ¬∃ x ∈ A, ∃ y ∈ A, Twins p q x y)
    {w : List ℕ} (hw : Legal w) :
    1/2 ≤ volume (omitted A w p) ∨ 1/2 ≤ volume (omitted A w q) := by
  have hu : Ioo (0:ℝ) 1 ⊆ omitted A w p ∪ omitted A w q := by
    intro z hz
    by_cases hp : graft w p z ∈ A
    · exact .inr ⟨hz,fun hq => h ⟨_,hp,_,hq,w,hw,z,hz,rfl,rfl⟩⟩
    exact .inl ⟨hz,hp⟩
  have ht := (measure_mono (μ := volume) hu).trans (measure_union_le _ _)
  rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_one] at ht
  by_contra! he
  exact (not_lt_of_ge ht) ((ENNReal.add_lt_add he.1 he.2).trans_eq (ENNReal.add_halves _))

theorem missing (hA : MeasurableSet A) (hp : Legal p) {w : List ℕ} (hw : Legal w)
    (c : ℝ≥0∞) (hc : c ≤ volume (gaussCylinder p))
    (h : 1/2 ≤ volume (omitted A w p)) :
    (1/2 * (1/2 * c * (1/2))) * volume (gaussCylinder w) ≤
      volume (gaussCylinder w ∩ (Ioo (0:ℝ) 1 ∩ Aᶜ)) := by
  have hm : MeasurableSet (omitted A w p) :=
    measurableSet_Ioo.inter ((graft_meas w p).measurable hA.compl)
  have hs : gaussWord p '' omitted A w p ⊆ Ioo (0:ℝ) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact gaussWord_mem_open_unit _ hp hz.1
  have ht := gaussWord_image_measure_ge w hw
    ((measurableEmbedding_gaussWord p).measurableSet_image' hm) hs
  rw [show (1/2 * (1/2*c*(1/2))) * volume (gaussCylinder w) =
    1/2*volume (gaussCylinder w)*(1/2*c*(1/2)) by ring]
  refine le_trans (mul_le_mul_right (le_trans (mul_le_mul'
    (mul_le_mul_right hc _) h) (gaussWord_image_measure_ge _ hp hm inter_subset_left)) _)
    (ht.trans (measure_mono ?_))
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  have hi := gaussWord_mem_open_unit p hp hz.1
  exact ⟨⟨_,hi,rfl⟩,gaussWord_mem_open_unit _ hw hi,hz.2⟩

theorem full {B : Set ℝ} (hm : MeasurableSet B) (hs : B ⊆ Ioo (0:ℝ) 1)
    {d : ℝ≥0∞} (hd : 0 < d)
    (hc : ∀ w, Legal w → d*volume (gaussCylinder w) ≤ volume (gaussCylinder w ∩ B)) :
    ∀ᵐ x ∂phase, x ∈ B := by
  let : (volume.restrict B).Regular := Measure.Regular.restrict_of_measure_ne_top
    (ne_top_of_le_ne_top (by simp) (measure_mono hs))
  have ht : d • phase ≤ volume.restrict B := by
    apply measure_le_of_gaussCylinder_bounds
    · apply (Measure.ae_smul_measure_le _)
      exact (ae_restrict_mem measurableSet_Ioo).and
        (volume_restrict_absolutelyContinuous_gaussMeasure.ae_le ae_gaussMeasure_irrational)
    intro w _ hw
    have hi : gaussCylinder w ⊆ Ioo (0:ℝ) 1 := by
      rintro _ ⟨z,hz,rfl⟩
      exact gaussWord_mem_open_unit w hw hz
    rw [Measure.smul_apply,smul_eq_mul,phase,
      Measure.restrict_apply (measurableSet_gaussCylinder w),
      Measure.restrict_apply (measurableSet_gaussCylinder w),inter_eq_left.mpr hi]
    exact hc w hw
  have hu := ht Bᶜ
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (s := B) hm.compl,
    compl_inter_self,measure_empty] at hu
  exact ae_iff.mpr ((mul_eq_zero.mp (le_bot_iff.mp hu)).resolve_left hd.ne')

theorem twins (hA : MeasurableSet A) (hs : A ⊆ Ioo (0:ℝ) 1) (ha : 0 < volume A)
    (hp : Legal p) (hq : Legal q) :
    ∃ x ∈ A, ∃ y ∈ A, Twins p q x y := by
  by_contra h
  let c := min (volume (gaussCylinder p)) (volume (gaussCylinder q))
  let d := 1/2*(1/2*c*(1/2))
  let B := Ioo (0:ℝ) 1 ∩ Aᶜ
  have hd : 0 < d := by
    have hc : 0 < c := lt_min (cylinder_positive hp) (cylinder_positive hq)
    have hu : (1/2:ℝ≥0∞) ≠ 0 := by norm_num
    exact ENNReal.mul_pos hu (mul_ne_zero (mul_ne_zero hu hc.ne') hu)
  have hu : ∀ᵐ x ∂phase, x ∈ B := by
    refine full (measurableSet_Ioo.inter hA.compl) inter_subset_left hd fun w hw => ?_
    rcases either_large h hw with he|he
    · exact missing hA hp hw c (min_le_left ..) he
    exact missing hA hq hw c (min_le_right ..) he
  have hh := ae_iff.mp (show ∀ᵐ x ∂phase, x ∉ A from hu.mono fun _ hx => hx.2)
  simp only [not_not,ofPred_mem_eq,phase,Measure.restrict_apply hA,inter_eq_left.mpr hs] at hh
  exact ha.ne' hh

end
end Tidal.Echo
