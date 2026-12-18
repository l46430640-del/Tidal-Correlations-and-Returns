import Tidal.Resolution.Cuts
import Tidal.Watch.Contrast
import Tidal.Trim.Escape

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open Deviation (bit median Agree)
open Letter (bits)
open Crossover (size size_pos log_size_pos First)
open scoped Classical ENNReal

def Break (x y : ℝ) (n : ℕ) :=
  Agree n x y ∧ (bits x n ≠ bits y n ∨ digit x n ≠ digit y n)

def Scale (r : ℕ → ℝ) := ∀ n, 0 < r n ∧ r n ≤ 1

variable {r : ℕ → ℝ} {C : ℝ}

theorem avoids (hr : Scale r) (hs : Summable r) (hC : 0 ≤ C) :
    ∀ᵐ x ∂phase, ∀ᶠ n in atTop, gaussMap^[n] x ∉ danger (r n) (C*(r n)^2) := by
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  have h (n : ℕ) : gaussMeasure (gaussMap^[n] ⁻¹' danger (r n) (C*(r n)^2)) ≤
      ENNReal.ofReal ((2*(1+7*C))*r n) := by
    rw [(measurePreserving_gaussMap.iterate _).measure_preimage (danger_meas ..).nullMeasurableSet]
    refine (equivalent.2 _).trans ?_
    rw [Measure.smul_apply,smul_eq_mul]
    refine (mul_le_mul_right ((Measure.restrict_apply_le _ _).trans
      (width hC (hr n).1 (hr n).2)) _).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),mul_assoc]
  exact Deviation.bc (hs.mul_left _) (.of_forall h)

theorem protects (hr : Scale r) (hs : Summable r) :
    ∀ᵐ x ∂phase, ∀ C : ℝ, ∀ᶠ n in atTop, ∀ y, Point y → Break x y n →
      C*(r n)^2 < Q x n ^ 2*|x-y| := by
  filter_upwards [point_ae,ae_all_iff.mpr fun C : ℕ => avoids hr hs (show 0 ≤ 4*(C:ℝ)
    by positivity)] with x hx ha C
  obtain ⟨D,hD⟩ := exists_nat_gt C
  filter_upwards [ha D] with n hn y hy hd
  by_contra! he
  have h := (Watch.expansion_bounds hx hy hd.1).2
  rw [Watch.time,two_mul,exp_add,exp_log (Q_pos _ _)] at h
  have hu : |gaussMap^[n] x-gaussMap^[n] y| ≤ 4*(D:ℝ)*(r n)^2 := by
    linarith only [h,he,mul_le_mul_of_nonneg_right hD.le (sq_nonneg (r n))]
  exact hn (caught (hx.iter n).1.1 (hy.iter n).1.1 (hr n).1 hu hd.2)

variable {r : ℕ → ℝ} {D : ℝ}

open Trim (avoid survive decrement)

/-- Given any fixed past, the next large digit still has a lower
probability of order 1/d. Sum the losses of survival mass. -/
theorem exceed (hr : Scale r) (hs : ¬Summable r) (hd : 0 < D) :
    ∀ᵐ x ∂phase, ∃ᶠ n in atTop, D/r n < digit x n := by
  let K := fun n => ⌊D/r n⌋₊
  have hz (N : ℕ) : phase (survive K N) = 0 := by
    by_contra hh
    let p := phase.real (survive K N)
    have hp : 0 < p := ENNReal.toReal_pos hh (measure_ne_top _ _)
    let f := fun n => phase.real (avoid K N (n+N))
    have step (n : ℕ) : r (n+N) ≤ (D+1)/p*(f n-f (n+1)) := by
      let i := n+N
      have hi : N ≤ i := by unfold i; omega
      obtain ⟨h₁,h₂⟩ := hr i
      have hw : (K i:ℝ)*r i ≤ D := (le_div_iff₀ h₁).mp (Nat.floor_le (div_pos hd h₁).le)
      have ha : r i ≤ (D+1)*(1/(K i+1:ℝ)) := by
        rw [mul_one_div,le_div_iff₀ (by positivity)]
        linarith only [hw,h₂]
      have hb : p*(1/(K i+1:ℝ)) ≤ f n-f (n+1) := by
        unfold f
        rw [show n+1+N = i+1 by unfold i; omega]
        exact le_sub_iff_add_le'.mpr (decrement K hi)
      refine ha.trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ D+1 by positivity)]
    apply hs
    rw [← summable_nat_add_iff N]
    apply summable_of_sum_range_le (c := (D+1)/p*f 0) fun n => (hr (n+N)).1.le
    intro n
    refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => step i).trans ?_
    rw [← Finset.mul_sum,Finset.sum_range_sub']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ measureReal_nonneg) (by positivity)
  have ht : ∀ᵐ x ∂phase, ∀ N, x ∉ survive K N := by
    exact ae_all_iff.mpr fun N => ae_iff.mpr (by simpa only [not_not] using! hz N)
  filter_upwards [ht] with x hx
  exact frequently_atTop.mpr fun N => by
    have hu := hx N
    simp only [survive,mem_ofPred_eq,not_forall,not_le] at hu
    obtain ⟨i,hi,hk⟩ := hu
    exact ⟨i,hi,(Nat.floor_lt (div_pos hd (hr i).1).le).mp hk⟩

end
end Tidal.Resolution
