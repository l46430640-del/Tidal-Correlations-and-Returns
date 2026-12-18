import Tidal.Echo.Flexible
import Tidal.Mixing.Kernel

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical ENNReal

variable {A E : Set ℝ} {f : ℝ → ℝ} {K : ℝ}

/-! Finite changes of the initial digits of a typical phase reach
every set of a fixed countable collection of positive measure. -/

open Mixing (J γ)

def tails (A : Set ℝ) (n : ℕ) :=
  J ∩ ⋃ w : GaussWords n, (gaussWord w.val) ⁻¹' A

theorem tails_meas (hA : MeasurableSet A) (n : ℕ) : MeasurableSet (tails A n) :=
  measurableSet_Ioo.inter (MeasurableSet.iUnion fun _ =>
    (measurableEmbedding_gaussWord _).measurable hA)

theorem large (hA : MeasurableSet A) (n : ℕ) :
    γ A / 2 ≤ volume (tails A n) := by
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),mul_comm]
  have he := (measurePreserving_gaussMap.iterate n).measure_preimage
    (tails_meas hA n).nullMeasurableSet
  have hh : γ A ≤ γ (gaussMap^[n] ⁻¹' tails A n) := by
    apply measure_mono_ae
    filter_upwards [gaussMeasure_absolutelyContinuous.ae_le point_ae] with x hx h
    exact ⟨(hx.iter n).1,mem_iUnion.mpr ⟨word x n,by
      rw [mem_preimage,hx.prefix]; exact h⟩⟩
  rw [he] at hh
  have hv := hh.trans (Entropy.equivalent.2 _)
  rwa [Measure.smul_apply,smul_eq_mul,phase,Measure.restrict_apply (tails_meas hA n),
    inter_eq_left.mpr (show tails A n ⊆ J from inter_subset_left)] at hv

def Joins (x y : ℝ) := ∃ n : ℕ, gaussMap^[n] x = gaussMap^[n] y

theorem visits (hA : MeasurableSet A) (ha : 0 < phase A) :
    ∀ᵐ x ∂phase, ∃ y ∈ A, Joins x y := by
  let B := J ∩ ⋃ n : ℕ, gaussMap^[n] ⁻¹' tails A n
  have hb : MeasurableSet B := measurableSet_Ioo.inter
    (MeasurableSet.iUnion fun n => (measurable_gaussMap.iterate n) (tails_meas hA n))
  have hc : 0 < γ A := pos_of_ne_zero fun h =>
    ha.ne' (volume_restrict_absolutelyContinuous_gaussMeasure h)
  have hd : 0 < (1/2:ℝ≥0∞)*(γ A/2) :=
    ENNReal.mul_pos (by norm_num) (ENNReal.div_ne_zero.mpr ⟨hc.ne',by norm_num⟩)
  have hf : ∀ᵐ x ∂phase, x ∈ B := by
    apply full hb inter_subset_left hd
    intro w hw
    rw [mul_right_comm]
    refine (mul_le_mul_right (large hA w.length) _).trans
      ((gaussWord_image_measure_ge _ hw (tails_meas hA _) inter_subset_left).trans
        (measure_mono ?_))
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨⟨z,hz.1,rfl⟩,gaussWord_mem_open_unit w hw hz.1,mem_iUnion.mpr ⟨w.length,?_⟩⟩
    rwa [mem_preimage,Deviation.cancel_word _ hw hz.1]
  filter_upwards [hf] with x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx.2
  obtain ⟨w,hw⟩ := mem_iUnion.mp hn.2
  refine ⟨_,hw,n,?_⟩
  have he := Deviation.cancel_word w.val w.property.2 hn.1
  rw [w.property.1] at he
  exact he.symm

theorem Joins.stays {x y : ℝ} (h : Joins x y) :
    ∀ᶠ i in atTop, gaussMap^[i] x = gaussMap^[i] y := by
  obtain ⟨n,hn⟩ := h
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_comm n k,Function.iterate_add_apply,hn]

theorem all_tails {P : ℝ → Prop} (h : ∀ᵐ z ∂phase, P z) :
    ∀ᵐ x ∂phase, ∀ y, Point y → Joins x y → P y := by
  obtain ⟨A,ha,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hu (w : List ℕ) (hw : Legal w) : ∀ᵐ z ∂phase, P (gaussWord w z) := by
    let V := J ∩ gaussWord w ⁻¹' A
    have hs : gaussWord w '' V ⊆ A ∩ J := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨hz.2,gaussWord_mem_open_unit _ hw hz.1⟩
    have hv : MeasurableSet V := measurableSet_Ioo.inter
      ((measurableEmbedding_gaussWord _).measurable hm)
    rw [phase,Measure.restrict_apply hm] at h0
    have he := (gaussWord_image_measure_ge _ hw hv inter_subset_left).trans
      ((measure_mono hs).trans h0.le)
    have h1 : 0 < 1/2*volume (gaussCylinder w) :=
      ENNReal.mul_pos (by norm_num) (cylinder_positive hw).ne'
    have h2 : volume V = 0 := (mul_eq_zero.mp (le_bot_iff.mp he)).resolve_left h1.ne'
    have hi : ∀ᵐ z ∂volume, z ∉ V := by simpa only [ae_iff,not_not,ofPred_mem_eq] using h2
    filter_upwards [ae_restrict_of_ae hi,ae_restrict_mem measurableSet_Ioo] with z hz hj
    exact by_contra fun ht => hz ⟨hj,ha ht⟩
  have hh : ∀ᵐ x ∂phase, ∀ n : ℕ, ∀ w : GaussWords n, P (gaussWord w.val (gaussMap^[n] x)) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun w =>
      volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
        ((measurePreserving_gaussMap.iterate n).quasiMeasurePreserving.ae
          (gaussMeasure_absolutelyContinuous.ae_le (hu _ w.property.2)))
  filter_upwards [hh] with x hx y hy hxy
  obtain ⟨n,hn⟩ := hxy
  have hv := hx n (word y n)
  rwa [hn,hy.prefix] at hv

def Freedom (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∀ y ∈ E, Joins (f x) (f y) → Flexible E f y

theorem freedom (h : Fiber E f K) (hf : Measurable f) :
    ∀ᵐ x ∂volume.restrict E, Freedom E f x := by
  filter_upwards [h.pull (all_tails (flexible_phase h hf))] with x hx y hy he
  exact hx _ (h.image _ hy) he _ hy rfl

end
end Tidal.Echo
