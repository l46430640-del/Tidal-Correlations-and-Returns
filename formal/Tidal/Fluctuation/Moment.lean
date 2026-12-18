import Tidal.Fluctuation.Backwards
import Tidal.Mixing.Dual

open Set Filter Topology Real
namespace Tidal.Fluctuation
noncomputable section
open BianchiIX MeasureTheory Mixing
open scoped ENNReal Classical

variable {x : ℝ} {n : ℕ} {s : ℝ} {f : ℝ → ℝ}

def tilt (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := exp (t*f x-|t|)

theorem test_tilt (hf : Test f) (t : ℝ) : Test (tilt t f) := by
  refine ⟨(measurable_const.mul hf.meas |>.sub measurable_const).exp,
    fun x hx => ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr ?_)⟩⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self t) (hf.unit hx).1).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hf.unit hx).2)

variable {t : ℝ}

theorem Stable.backward (hf : Stable (n+1) s f) (hs : 0 ≤ s) (hx : x ∈ J) (j : ℕ) :
    |f (branch j x)-P f x| ≤ 10*s := by
  have hu : x ∈ I := Ioo_subset_Icc_self hx
  rw [abs_sub_comm,← Real.norm_eq_abs]
  refine ((hf.centered hu (f (branch j x))).norm_le_of_bounded
    ((total hu).mul_right (10*s)) ?_).trans_eq (one_mul _)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (positive hu _)]
  exact mul_le_mul_of_nonneg_left (hf.branch_diff hs hx i j) (positive hu _).le

theorem increment {a b c : ℝ} (ht : |t| *c ≤ 1) (h : |a-b| ≤ c) :
    exp (t*a-|t|) ≤ (1+(|t| *c)^2+t*(a-b))*exp (t*b-|t|) := by
  rw [show t*a-|t| = t*(a-b)+(t*b-|t|) by ring,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have he : |t*(a-b)| ≤ |t| *c := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (he.trans ht))).2
  have hp := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hp
  linarith only [hp,hh]

theorem Stable.tilt_step (hf : Stable (n+1) s f) (hs : 0 ≤ s) (ht : |t| *(10*s) ≤ 1)
    (hx : x ∈ J) : P (tilt t f) x ≤ exp ((|t| *(10*s))^2)*tilt t (P f) x := by
  have hu : x ∈ I := Ioo_subset_Icc_self hx
  let v := (|t| *(10*s))^2
  have he := (((total hu).mul_right (1+v)).add ((hf.centered hu (P f x)).mul_left t)).mul_right
    (tilt t (P f) x)
  rw [sub_self,mul_zero,add_zero,one_mul] at he
  refine (hasSum_le ?_ ((test_tilt hf.toTest t).sum hu) he).trans ?_
  · intro i
    exact (mul_le_mul_of_nonneg_left (increment ht (hf.backward hs hx i)) (positive hu i).le).trans_eq
      (by unfold tilt v; ring)
  exact mul_le_mul_of_nonneg_right ((add_comm ..).le.trans (add_one_le_exp v)) (exp_pos _).le

theorem mean_step (hf : Test f) : (∫ x, P f x ∂γ) = ∫ x, f x ∂γ := stationary hf 1

theorem Stable.close (hf : Stable 0 s f) (hs : 0 ≤ s) (hx : x ∈ J) :
    |f x-(∫ y, f y ∂γ)| ≤ 10*s := by
  have hh := norm_integral_le_of_norm_le_const (μ := γ)
    (f := fun y => f x-f y) (C := 9*s) (by
      filter_upwards [ae_gaussMeasure_mem_unit] with y hy
      rw [Real.norm_eq_abs]
      exact hf.final hs hx hy)
  rw [integral_sub (integrable_const _) hf.integrable,integral_const,probReal_univ,
    one_smul,Real.norm_eq_abs] at hh
  linarith only [hh,hs]

/-- Exponential moment for a function of n observed letters. -/
theorem Stable.moment (hf : Stable n s f) (hs : 0 ≤ s) (ht : |t| *(10*s) ≤ 1) :
    (∫ x, tilt t f x ∂γ) ≤ exp (t*(∫ x, f x ∂γ)-|t|+n*(|t| *(10*s))^2+1) := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    let C := exp (t*(∫ x, f x ∂γ)-|t|+1)
    have he : ∀ᵐ x ∂γ, tilt t f x ≤ C := by
      filter_upwards [ae_gaussMeasure_mem_unit] with x hx
      apply exp_le_exp.mpr
      have hl := (mul_le_mul_of_nonneg_left (hf.close hs hx) (abs_nonneg t)).trans ht
      rw [← abs_mul] at hl
      linarith only [(abs_le.mp hl).2]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae (test_tilt hf.toTest t).integrable (integrable_const C) he
  | succ n ih =>
    have hg := (test_tilt hf.toTest t)
    have hi := (test_tilt hf.image t)
    let v := (|t| *(10*s))^2
    rw [← mean_step hg,← mean_step hf.toTest]
    have hm := integral_mono_ae hg.image.integrable (hi.integrable.const_mul (exp v))
      (ae_gaussMeasure_mem_unit.mono fun _ h => hf.tilt_step hs ht h)
    rw [integral_const_mul] at hm
    refine hm.trans ((mul_le_mul_of_nonneg_left (ih (hf.step hs)) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,Nat.cast_succ]
    congr 1
    unfold v
    ring

end
end Tidal.Fluctuation
