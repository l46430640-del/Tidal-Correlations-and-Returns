import Tidal.Images.Sums
import Tidal.Images.Integral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

def Bin (u v : ℝ) (B : Set ℝ) := Ioo u v ⊆ B ∧ B ⊆ Icc u v

def Good (A r g : ℕ → ℝ) (f : ℝ → ℝ) (ε u v : ℝ) (B : Set ℝ) :=
  ∀ᶠ n in atTop, |sum (fun i => r i ∈ B) g n/A n - (∫ x in u..v, f x / x)| ≤
    4*ε*(log v-log u)

theorem adjacent (hu : 0 < u) (hw : u ≤ w) (hv : w ≤ v) (hf : ContinuousOn f (Icc u v))
    (hl : Good A r g f ε u w (B ∩ Iio w)) (hh : Good A r g f ε w v (B ∩ Ici w)) :
    Good A r g f ε u v B := by
  filter_upwards [hl,hh] with n h1 h2
  have hd : sum (fun i => r i ∈ B) g n = sum (fun i => r i ∈ B ∩ Iio w) g n +
      sum (fun i => r i ∈ B ∩ Ici w) g n := by
    unfold sum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : r i < w
    · simp [h,h.not_ge]
    simp [h,le_of_not_gt h]
  have he := weighted hu hw (hf.mono (Icc_subset_Icc_right hv))
  have ht := weighted (hu.trans_le hw) hv (hf.mono (Icc_subset_Icc_left hw))
  rw [hd,add_div,← intervalIntegral.integral_add_adjacent_intervals he ht,add_sub_add_comm]
  exact (abs_add_le ..).trans (by linarith only [h1,h2])

theorem split (h : Bin u v B) (hw : u < w) (hv : w < v) :
    Bin u w (B ∩ Iio w) ∧ Bin w v (B ∩ Ici w) := by
  exact ⟨⟨fun _ ht => ⟨h.1 ⟨ht.1,ht.2.trans hv⟩,ht.2⟩,
    fun _ ht => ⟨(h.2 ht.1).1,le_of_lt ht.2⟩⟩,⟨fun _ ht => ⟨h.1 ⟨hw.trans ht.1,ht.2⟩,ht.1.le⟩,
    fun _ ht => ⟨ht.2,(h.2 ht.1).2⟩⟩⟩

end
end Tidal.Images
