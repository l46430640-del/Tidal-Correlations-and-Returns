import Tidal.Cluster.Sector
import Tidal.Section.Volume
import Tidal.Scale.Interval

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Scale (D D_pos prefix_difference)

variable {x y a b : ℝ} {n : ℕ} {C : Set ℝ}

private theorem low (x : ℝ) (n : ℕ) (ha : a ∈ Ioo (0:ℝ) (1/10000)) :
    D x n a ≤ 10001/10000*Q x n := by
  obtain ⟨_,hh,he⟩ := gaussDenoms_bounds (digits x) n
  unfold D Q gaussDenom
  linarith only [mul_le_mul_of_nonneg_left ha.2.le hh,he]

theorem short_distance (x : ℝ) (n : ℕ)
    (ha : a ∈ Ioo (0:ℝ) (1/10000)) (hb : b ∈ Ioo (0:ℝ) (1/10000)) :
    (10000/10001:ℝ)^2*mesh x n*|a-b| ≤ |branch x n a-branch x n b| := by
  have he := congrArg abs (prefix_difference x n hb.1.le ha.1.le)
  have h₁ := D_pos x n ha.1.le
  have h₂ := D_pos x n hb.1.le
  have hq := Q_pos x n
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_div,abs_of_pos (mul_pos h₂ h₁)] at he
  rw [he,div_eq_inv_mul |a-b|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hu := mul_le_mul (low x n hb) (low x n ha) h₁.le (by positivity)
  refine le_trans ?_ (one_div_le_one_div_of_le (mul_pos h₂ h₁) hu |>.trans_eq (one_div _))
  unfold mesh
  field_simp
  norm_num

/-- Near zero the image of a set of tails occupies nearly its full
denominator scale. No distortion of the opposite endpoint is charged. -/
theorem short_fan (x : ℝ) (n : ℕ) (hc : C ⊆ Ioo (0:ℝ) (1/10000)) :
    ENNReal.ofReal ((10000/10001:ℝ)^2*mesh x n*phase.real C) ≤ volume (fan x n C) := by
  have hp := positive x n
  have hh : C ⊆ Ioo (0:ℝ) 1 := hc.trans (Ioo_subset_Ioo le_rfl (by norm_num))
  have hm : branch x n '' C ⊆ cyl x n := image_mono hh
  have hv : volume (branch x n '' C) = phase (branch x n '' C) := by
    rw [phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr (hm.trans (cyl_sub _))]
  rw [ENNReal.ofReal_mul (by positivity),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr hh]
  refine (Section.length_lower (S := C) (by positivity)
    (fun _ ha _ hb => short_distance x n (hc ha) (hc hb))).trans ?_
  rw [hv]
  refine (measure_mono_ae (t := fan x n C) ?_).trans (Measure.restrict_apply_le ..)
  filter_upwards [point_ae] with y hy he
  refine ⟨hy,(matchAt hy).mp (hm he),?_⟩
  obtain ⟨t,ht,rfl⟩ := he
  have he := cancel_word (word x n).val (word x n).property.2 (hh ht)
  rw [(word x n).property.1] at he
  change gaussMap^[n] (branch x n t) = t at he
  rw [he]
  exact ht

end
end Tidal.Cluster
