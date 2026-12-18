import Tidal.Deviation.Tail

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! Conditioning on arbitrary prefixes of unrelated depths. -/

variable {i j : ℕ}

theorem lower_cylinder (w : GaussWords i) :
    ((1/2)*phase (gaussCylinder w.val)) • phase ≤
      (phase.restrict (gaussCylinder w.val)).map gaussMap^[i] := by
  have hc := measurableSet_gaussCylinder w.val
  apply Measure.le_iff.mpr
  intro A ha
  rw [Measure.map_apply (measurable_gaussMap.iterate _) ha,Measure.restrict_apply' hc,
    Measure.smul_apply,smul_eq_mul,phase,Measure.restrict_apply' measurableSet_Ioo,
    Measure.restrict_apply' measurableSet_Ioo,Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_left.mpr (cyl_sub w)]
  refine (gaussWord_image_measure_ge w.val w.property.2
    (ha.inter measurableSet_Ioo) inter_subset_right).trans (measure_mono ?_)
  rintro y ⟨x,⟨hx,hu⟩,rfl⟩
  have he := cancel_word w.val w.property.2 hu
  rw [w.property.1] at he
  have hs : gaussWord w.val x ∈ gaussCylinder w.val := ⟨x,hu,rfl⟩
  exact ⟨⟨show gaussMap^[i] (gaussWord w.val x) ∈ A from he.symm ▸ hx,hs⟩,cyl_sub w hs⟩

theorem two_tails (w : GaussWords i × GaussWords j) {B : Set Pair} (hb : MeasurableSet B) :
    area (box w ∩ moves i j ⁻¹' B) ∈ Icc ((1/4)*area B*area (box w))
      (4*area B*area (box w)) := by
  refine ⟨?_,on_box w hb⟩
  have h := Measure.prod_mono (lower_cylinder w.1) (lower_cylinder w.2)
  rw [Measure.map_prod_map _ _ (measurable_gaussMap.iterate i) (measurable_gaussMap.iterate j),
    Measure.prod_restrict,Measure.prod_smul_left,Measure.prod_smul_right] at h
  have he := h B
  rw [Measure.map_apply ((measurable_gaussMap.iterate i).prodMap (measurable_gaussMap.iterate j)) hb,
    Measure.restrict_apply' ((measurableSet_gaussCylinder _).prod (measurableSet_gaussCylinder _)),
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul] at he
  rw [inter_comm]
  refine le_trans (le_of_eq ?_) he
  unfold box
  rw [Measure.prod_prod]
  rw [show (1:ℝ≥0∞)/4 = (1/2)*(1/2) by
    simp only [one_div,← ENNReal.mul_inv (Or.inl (by norm_num : (2:ℝ≥0∞) ≠ 0))
      (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ 0))]
    norm_num]
  ring

end
end Tidal.Deviation
