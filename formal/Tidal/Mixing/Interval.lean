import Tidal.Mixing.Dual

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! A Lipschitz majorant suffices for the variance estimate.
We need no assumptions on the later event. -/

variable {x a b t L : ℝ} {s A : Set ℝ} {f : ℝ → ℝ}

def decay (n : ℕ) := (15/16:ℝ)^n

theorem decay_pos (n : ℕ) : 0 < decay n := by unfold decay; positivity

theorem decay_cost (n : ℕ) : (7/8:ℝ)^n * (decay n)⁻¹ ≤ decay n := by
  rw [← div_eq_mul_inv,div_le_iff₀ (decay_pos n),decay,← mul_pow]
  gcongr
  norm_num

theorem cap (hf : Test f) (hL : 0 ≤ L) (hl : Slope L f) (hx : x ∈ I) (n : ℕ) :
    P^[n] f x ≤ (∫ y, f y ∂γ) + (7/8)^n*L := by
  let K := (7/8)^n * L
  have hK : 0 ≤ K := by unfold K; positivity
  have hi := (hf.iterated n).integrable
  calc
    _ = ∫ _ : ℝ, P^[n] f x ∂γ := by simp
    _ ≤ ∫ y, P^[n] f y + K ∂γ := by
      apply integral_mono_ae (integrable_const _) (hi.add (integrable_const K))
      filter_upwards [ae_gaussMeasure_mem_unit] with y hy
      have hb : |x-y| ≤ 1 := abs_le.mpr
        ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
      have h : |P^[n] f x-P^[n] f y| ≤ K := (iterate hf hL hl n _ hx _
        (Ioo_subset_Icc_self hy)).trans (mul_le_of_le_one_right hK hb)
      change P^[n] f x ≤ P^[n] f y + K
      linarith only [(abs_le.mp h).2]
    _ = _ := by rw [integral_add hi (integrable_const K),stationary hf]; simp [K]

theorem length_bound (h : a ≤ b) : γ.real (Icc a b) ≤ 2*(b-a) := by
  have hh := Entropy.equivalent.2 (Icc a b)
  rw [Measure.smul_apply,smul_eq_mul] at hh
  have ht : phase (Icc a b) ≤ ENNReal.ofReal (b-a) := by
    rw [← Real.volume_Icc]
    exact Measure.restrict_le_self _
  have he := ENNReal.toReal_mono (by finiteness) (hh.trans (mul_le_mul_right ht _))
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at he

def tent (a b t x : ℝ) :=
  max (1-max ((|x-(a+b)/2|-(b-a)/2)/t) 0) 0

theorem tent_test (a b t : ℝ) : Test (tent a b t) := by
  refine ⟨by unfold tent; fun_prop,?_⟩
  intro x _
  unfold tent
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (le_max_right ..)) zero_le_one⟩

theorem tent_lip (a b : ℝ) (ht : 0 < t) : Slope t⁻¹ (tent a b t) := by
  intro x _ y _
  unfold tent
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ht,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ ht.le
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x-(a+b)/2) (y-(a+b)/2)

theorem inside (ht : 0 < t) (hx : x ∈ Icc a b) : tent a b t x = 1 := by
  have ha : |x-(a+b)/2| ≤ (b-a)/2 :=
    abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [tent,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) ht.le),sub_zero,
    max_eq_left zero_le_one]

theorem outside (ht : 0 < t) (hx : x ∉ Icc (a-t) (b+t)) : tent a b t x = 0 := by
  have ha : (b-a)/2 + t ≤ |x-(a+b)/2| := by
    by_contra! h
    exact hx ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
  exact max_eq_right (sub_nonpos.mpr (le_max_of_le_left ((le_div_iff₀ ht).mpr (by linarith))))

end
end Tidal.Mixing
