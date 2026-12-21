import Tidal.Polarity.Dynamics
import BianchiIX.Statistics.GaussDigits
import Tidal.Statistics.Domination

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}

theorem first (k : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) : digit (gaussInv k x) 0 = k := by
  change ⌊1/gaussInv k x⌋₊ = k
  rw [gaussInv,one_div_one_div,Nat.floor_eq_iff (by linarith only [hx.1,Nat.cast_nonneg (α := ℝ) k])]
  exact ⟨le_add_of_nonneg_right hx.1.le,add_lt_add_right hx.2 _⟩

theorem pull (hi : step ⁻¹' E = E) (b : Bool) (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a)
    (hx : x ∈ Ioo (0:ℝ) 1) (he : x ∈ sheet E (side b w.sum)) : gaussWord w x ∈ sheet E b := by
  induction w generalizing b with
  | nil => exact he
  | cons k w ih =>
    have hw' : ∀ a ∈ w, 1 ≤ a := fun a ha => hw a (by simp [ha])
    have hz := gaussWord_mem_open_unit w hw' hx
    rw [List.sum_cons,side_add] at he
    change (b,gaussInv k (gaussWord w x)) ∈ E
    rw [← hi,mem_preimage,step]
    simp only [first k hz,gaussMap_gaussInv_nat hz (hw k (by simp))]
    exact ih (side b k) hw' he

def size (E : Set (Bool × ℝ)) (b : Bool) := volume (Ioo (0:ℝ) 1 ∩ sheet E b)

theorem size_pos (hm : MeasurableSet E) (hi : step ⁻¹' E = E) (hb : 0 < size E b) :
    0 < size E (!b) := by
  have hw : ∀ k ∈ ([1] : List ℕ), 1 ≤ k := by simp
  have h1 : 0 < volume (gaussCylinder [1]) := by
    rw [show gaussCylinder [1] = Ioo (1/((1:ℝ)+1)) 1 by
      simpa using gaussCylinder_singleton 1,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h := gaussWord_image_measure_ge [1] hw
    (measurableSet_Ioo.inter (msheet hm b)) inter_subset_left
  refine ((pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) h1.ne') hb.ne')).trans_le h).trans_le (measure_mono ?_)
  rintro _ ⟨x,⟨hx,he⟩,rfl⟩
  exact ⟨gaussWord_mem_open_unit _ hw hx,pull hi (!b) [1] hw hx
    (by simpa [side_one] using he)⟩

theorem positive (hm : MeasurableSet E) (hi : step ⁻¹' E = E) (he : law E ≠ 0) :
    ∀ b, 0 < size E b := by
  have hx (i : Bool) (h : gaussMeasure (sheet E i) ≠ 0) : 0 < size E i :=
    (pos_iff_ne_zero.mpr (mul_ne_zero h (ENNReal.ofReal_pos.mpr log_two_pos).ne')).trans_le
      (gauss_volume_lower (msheet hm _))
  by_cases hz : gaussMeasure (sheet E false) = 0
  · have h1 : gaussMeasure (sheet E true) ≠ 0 := by
      intro ht
      simp [value hm,hz,ht] at he
    have hp := hx true h1
    rintro (_|_)
    · exact size_pos hm hi hp
    exact hp
  have hp := hx false hz
  rintro (_|_)
  · exact hp
  exact size_pos hm hi hp

theorem full (hm : MeasurableSet E) (hi : step ⁻¹' E = E) (he : law E ≠ 0) (b : Bool) :
    gaussMeasure (sheet E b)ᶜ = 0 := by
  have hp := positive hm hi he
  have h := lt_min (hp false) (hp true)
  apply full_section (msheet hm b) h.ne'
  intro w hw
  refine ⟨sheet E (side b w.sum),msheet hm _,?_,fun _ hx hg => pull hi b w hw hx hg⟩
  cases side b w.sum
  · exact min_le_left ..
  exact min_le_right ..

theorem ergodic : Ergodic step law := by
  refine ⟨preserves,?_⟩
  constructor
  intro E hm hi
  have h : law E = 0 ∨ law Eᶜ = 0 := by
    by_cases he : law E = 0
    · exact Or.inl he
    right
    have hc (b : Bool) : gaussMeasure (sheet Eᶜ b) = 0 := full hm hi he b
    rw [value hm.compl,hc,hc,zero_add,mul_zero]
  simpa [eventuallyConst_set'] using h

end
end Tidal.Polarity
