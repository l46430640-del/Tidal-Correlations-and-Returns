import Tidal.Cluster.Scale
import Tidal.Deviation.Bounds

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

def fan (x : ℝ) (n : ℕ) (C : Set ℝ) :=
  {y | Point y ∧ Agree n x y ∧ gaussMap^[n] y ∈ C}

def sector (x : ℝ) (n : ℕ) (a b : ℝ) := fan x n (Ioo a b)

variable {a b x y z : ℝ} {n i : ℕ}

theorem fan_size (x : ℝ) (n : ℕ) {C : Set ℝ} (hc : MeasurableSet C) :
    ENNReal.ofReal (mesh x n/4*phase.real C) ≤ volume (fan x n C) := by
  have h := lower_cylinder (word x n) C
  have hq : phase C = ENNReal.ofReal (phase.real C) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hl : phase (cyl x n) = ENNReal.ofReal (len x n) := by
    rw [phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr (show cyl x n ⊆ Ioo (0:ℝ) 1 from cyl_sub _),Entropy.length]
  rw [Measure.map_apply (measurable_gaussMap.iterate _) hc,
    Measure.restrict_apply' (measurableSet_gaussCylinder _),Measure.smul_apply,smul_eq_mul,hq] at h
  refine le_trans ?_ (h.trans (le_trans (measure_mono_ae (t := fan x n C) ?_)
    (Measure.restrict_apply_le ..)))
  · rw [← show cyl x n = gaussCylinder (word x n).val from rfl,hl,
      ← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_div_of_pos two_pos,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by have := len_pos x n; positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (measureReal_nonneg)
    exact le_trans (le_of_eq (by rw [mesh]; ring)) (mul_le_mul_of_nonneg_left
      (len_bounds x n).1 (by norm_num : (0:ℝ) ≤ 1/2))
  filter_upwards [point_ae] with y hy hh
  exact ⟨hy,(matchAt hy).mp hh.2,hh.1⟩

theorem sector_size (x : ℝ) (n : ℕ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ENNReal.ofReal (mesh x n/4*(b-a)) ≤ volume (sector x n a b) := by
  have h := fan_size x n (measurableSet_Ioo (a := a) (b := b))
  rwa [measureReal_def,phase,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo ha hb),Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at h

end
end Tidal.Cluster
