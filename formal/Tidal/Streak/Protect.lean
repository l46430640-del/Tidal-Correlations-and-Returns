import Tidal.Resolution.Records

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

variable {r : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem avoids (a : ℝ) (hs : Summable r) :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ n in atTop, r n ≤ |gaussMap^[n] x-a| := by
  let V := fun n => Ioo (a-r n) (a+r n)
  have ht (i : ℕ) : gaussMeasure (gaussMap^[i] ⁻¹' V i) ≤ ENNReal.ofReal (4*r i) := by
    rw [(measurePreserving_gaussMap.iterate _).measure_preimage measurableSet_Ioo.nullMeasurableSet]
    refine (equivalent.2 _).trans ?_
    rw [Measure.smul_apply,smul_eq_mul]
    refine (mul_le_mul_right (Measure.restrict_apply_le _ _) _).trans ?_
    rw [Real.volume_Ioo,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    exact le_of_eq (congrArg _ (by ring))
  filter_upwards [bc (hs.mul_left 4) (.of_forall ht)] with x hx
  filter_upwards [hx] with i hi
  exact le_of_not_gt fun h => hi ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩

theorem margin (hs : Summable r) :
    ∀ᵐ x ∂phase, ∀ᶠ n in atTop, Margin x n (r n) := by
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  filter_upwards [avoids 0 hs,avoids 1 hs,avoids median hs,ae_gaussMeasure_mem_unit,
    ae_gaussMeasure_irrational] with x ha hb hc hx hv
  filter_upwards [ha,hb,hc] with n h₀ h₁ h₂
  have ht := (Point.iter ⟨hx,hv⟩ n).1
  rw [sub_zero,abs_of_pos ht.1] at h₀
  rw [abs_of_neg (sub_neg.mpr ht.2)] at h₁
  exact ⟨h₀,by linarith,h₂⟩

/-- Only three cuts matter for one bit, even when earlier digits differ. -/
theorem protected_bits (hr : ∀ i, 0 < r i) (hs : Summable r) :
    ∀ᵐ x ∂phase, ∀ᶠ n in atTop, ∀ y, Point y → bits x n ≠ bits y n →
      r n ≤ 4*(Q x n ^ 2 * |x-y|) := by
  filter_upwards [point_ae,margin hs] with x hx ht
  filter_upwards [ht] with n hn y hy hd
  have h : len x n/2*r n ≤ |x-y| :=
    le_of_not_gt fun hh => hd (hn.stable hx hy (hr _) hh).2
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (len_bounds x n).1 (show (0:ℝ) ≤ 2 by norm_num)) (hr n).le
  have hp := Q_pos x n
  have he := hu.trans h
  field_simp at he
  linarith only [he]

def Protected (E : Set ℝ) (f : ℝ → ℝ) (r : ℕ → ℝ) (l : ℝ) :=
  ∀ C > 0, ∀ᶠ n in atTop, ∀ m ∈ E, bits (f l) n ≠ bits (f m) n →
    C*r n < Q (f l) n ^ 2 * |l-m|

theorem protected_on (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    (hr : ∀ i, 0 < r i) (hs : Summable r) :
    ∀ᵐ l ∂volume.restrict E, Protected E f r l := by
  obtain ⟨_,hb⟩ := Resolution.fiber h he hf
  obtain ⟨K,_,ht⟩ := h.comparison
  have hu (d : ℕ) := hb.pull (protected_bits (r := fun n => ((d:ℝ)+1)*r n)
    (fun n => mul_pos (by positivity) (hr n)) (hs.mul_left _))
  filter_upwards [ae_restrict_mem he,ae_all_iff.mpr hu] with l hl hx C _
  obtain ⟨d,hd⟩ := exists_nat_gt (4*exp K*C)
  filter_upwards [hx d] with n hn m hm hdiff
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*exp K by positivity)
  have hv := hn _ (hb.image m hm) hdiff
  have hw := mul_le_mul_of_nonneg_left (ht l hl m hm).2 (sq_nonneg (Q (f l) n))
  linarith only [hv,hw,mul_lt_mul_of_pos_right hd (hr n),(hr n)]

end
end Tidal.Streak
