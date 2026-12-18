import Tidal.Grid.Sparse
import Tidal.Grid.Cylinder

open Set Filter Topology Real
namespace Tidal.Grid
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped ENNReal Classical

variable {A u C : ℝ} {i : ℕ}

theorem geometric (i : ℕ) : (∑ k ∈ Finset.range (i+1), (1/2:ℝ)^k) ≤ 2 := by
  have h := geom_sum_mul (1/2:ℝ) (i+1)
  linarith only [h,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (i+1)]

private theorem total (hA : 0 < A) (hu : 0 < u) (i : ℕ) :
    (∑ k ∈ Finset.range (i+1), 2*charge A u k) ≤
      266240*A*u^3+1024*(i+1:ℝ)*u^2 := by
  simp only [charge,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (geometric i)
    (show 0 ≤ A*u^3 by positivity)]

private theorem pay (hA : 0 < A) (h : A*rate i^2 ≤ C) :
    266240*A*thin i^3+1024*(i+1:ℝ)*thin i^2 ≤ (266240*C+1024)*loss i := by
  have hp := scale_pos i
  have hr := (rate_mem i).1
  have hc := (show 0 < A*rate i^2 by positivity).trans_le h
  have h₁ : A*thin i^3 ≤ C*loss i := by
    rw [thin,loss]
    field_simp
    exact h.trans (le_mul_of_one_le_left hc.le (scale_one i))
  have h₂ : (i+1:ℝ)*thin i^2 ≤ loss i := by
    rw [thin,loss]
    field_simp
    exact rate_bound i
  linarith only [h₁,h₂]

def risk (A u : ℝ) (i : ℕ) :=
  ⋃ k ∈ Finset.range (i+1), gaussMap^[i-k] ⁻¹' hazard A u k

theorem estimate (hA : 0 < A) (h : A*rate i^2 ≤ C) :
    gaussMeasure (risk A (thin i) i) ≤ ENNReal.ofReal ((266240*C+1024)*loss i) := by
  obtain ⟨hu,hv⟩ := thin_mem i
  have hc (k : ℕ) :
      gaussMeasure (gaussMap^[i-k] ⁻¹' hazard A (thin i) k) ≤
        ENNReal.ofReal (2*charge A (thin i) k) := by
    rw [(measurePreserving_gaussMap.iterate _).measure_preimage
      (measurable ..).nullMeasurableSet,ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_ofNat]
    refine (equivalent.2 _).trans ?_
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (cost hA hu hv k) _
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun k _ => hc k)).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by unfold charge; positivity)]
  exact ENNReal.ofReal_le_ofReal ((total hA hu i).trans (pay hA h))

/-- A single lattice per jump index protects every earlier round.
No independence between fractional parts is assumed. -/
theorem avoids (A : ℕ → ℝ) (h : ∀ i, 0 < A i ∧ A i*rate i^2 ≤ C) :
    ∀ᵐ x ∂phase, ∀ᶠ i in atTop, gaussMap^[i] x < thin i →
      ∀ a ≤ i, gaussMap^[a] x ∉ edge (A i) (64*thin i^2/Q (gaussMap^[a] x) (i-a)^2) := by
  have hc i := estimate (h i).1 (h i).2
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  filter_upwards [bc (saved.mul_left _) (.of_forall hc)] with x hx
  filter_upwards [hx] with i hi he a ha hu
  apply hi
  refine mem_iUnion₂.mpr ⟨i-a,Finset.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_sub_self ha]
  refine ⟨?_,hu⟩
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel ha]

end
end Tidal.Grid
