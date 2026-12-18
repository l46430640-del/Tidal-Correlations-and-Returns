import Tidal.Resolution.Cuts

open Set Filter Topology Real
namespace Tidal.Grid
noncomputable section
open MeasureTheory
open scoped ENNReal

variable {A D v y x : ℝ}

def edge (A v : ℝ) := {x : ℝ | ∃ j : ℤ, |x-j/A| ≤ v}

/-- Only the boundaries meeting a short interval matter. -/
theorem fringe (hA : 0 < A) (hD : 0 ≤ D) (hv : 0 ≤ v) (y : ℝ) :
    volume (Resolution.near y D ∩ edge A v) ≤
      ENNReal.ofReal ((2*A*(D+v)+2)*(2*v)) := by
  let z := A*(y-D-v)
  let k := ⌊z⌋
  let w := 2*A*(D+v)
  let N := ⌊w⌋₊+2
  have hw : 0 ≤ w := by unfold w; positivity
  have cover : Resolution.near y D ∩ edge A v ⊆
      ⋃ i ∈ Finset.range N, Resolution.near ((k+i:ℝ)/A) v := by
    rintro x ⟨⟨h₁,h₂⟩,j,hj⟩
    obtain ⟨h₃,h₄⟩ := abs_le.mp hj
    have hl : z ≤ j := by
      have h := (le_div_iff₀ hA).mp (show y-D-v ≤ (j:ℝ)/A by linarith)
      rwa [mul_comm] at h
    have hu : (j:ℝ) ≤ z+w := by
      have h := (div_le_iff₀ hA).mp (show (j:ℝ)/A ≤ y+D+v by linarith)
      unfold z w
      linarith only [h]
    have hkj : k ≤ j := by exact_mod_cast (Int.floor_le z).trans hl
    have hi : ((j-k).toNat:ℝ) = j-(k:ℝ) := by
      rw [← Int.cast_sub,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hkj)]
    have hn : (j-k).toNat < N := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      rw [hi]
      unfold N k
      push_cast
      linarith only [hu,Int.lt_floor_add_one z,Nat.lt_floor_add_one w]
    apply mem_iUnion₂.mpr
    refine ⟨_,Finset.mem_range.mpr hn,?_⟩
    rw [hi,add_sub_cancel]
    exact ⟨by linarith only [h₃],by linarith only [h₄]⟩
  refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have he (x : ℝ) : volume (Resolution.near x v) = ENNReal.ofReal (2*v) := by
    rw [Resolution.near,volume_Icc,show x+v-(x-v)=2*v by ring]
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (N:ℝ) = ⌊w⌋₊+(2:ℝ) by unfold N; push_cast; rfl]
  exact add_le_add_left (Nat.floor_le hw) _

end
end Tidal.Grid
