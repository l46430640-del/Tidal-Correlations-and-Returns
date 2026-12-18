import Tidal.Spectrum.Ratio

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

open Particle

/-! Both calibrations recover the exact ratio. For very large
shapes the conditioning of the negative crossing is polynomial. -/

def negative (q : ℝ) := Cuts.passage (q^2)
def recover (z : ℂ) :=
  if z.re < 0 then Function.invFunOn negative (Ioi 1) z.re
  else 1+Ranks.decode z.re

theorem comparison {q p : ℝ} (hq : 1 < q) (hp : 1 < p) :
    |q-p| ≤ (q^2-1)*(p^2-1)*|negative q-negative p| := by
  have hq' := one_lt_pow₀ hq (by decide : 2 ≠ 0)
  have hp' := one_lt_pow₀ hp (by decide : 2 ≠ 0)
  have h := passage_stable hq' hp'
  rw [sq_sub_sq,abs_mul,abs_of_pos (by linarith : 0 < q+p)] at h
  unfold negative
  nlinarith only [h,mul_le_mul_of_nonneg_right (show 1 ≤ q+p by linarith) (abs_nonneg (q-p)),
    abs_nonneg (q-p)]

theorem recovered {q : ℝ} (hq : 1 < q) :
    Function.invFunOn negative (Ioi 1) (negative q) = q := by
  have hh : Set.InjOn negative (Ioi 1) := by
    intro x hx y hy he
    have hs := comparison hx hy
    rwa [he,sub_self,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hs
  exact hh.leftInvOn_invFunOn hq

theorem recovery {V : Velocity} {r : Polar} {ℓ : ℝ}
    (hr : r.valid) (hl : 0 < ℓ) (hv : V.unit) (he : event r) :
    ratio (Boost.rest r ℓ V) = recover (S r) ∧ 1 < recover (S r) ∧
    (passage r → negative (recover (S r)) = (S r).re) := by
  obtain ⟨hq,hp,hf⟩ := calibration hr hl hv he
  rw [Boost.index hv hr hl] at hp hf
  rcases he with ha|ha
  · have hl := congrArg Complex.re (hp ha)
    rw [Complex.ofReal_re] at hl
    have hh : recover (S r) = ratio (Boost.rest r ℓ V) := by
      rw [recover,if_pos ha.2,hl]
      exact recovered hq
    rw [hh]
    exact ⟨rfl,hq,fun _ => hl.symm⟩
  have hh : recover (S r) = ratio (Boost.rest r ℓ V) := by
    rw [recover,if_neg (not_lt.mpr (zero_le_one.trans ha.2.le))]
    exact (hf ha).2.2
  rw [hh]
  exact ⟨rfl,hq,fun hp => False.elim ((not_lt.mpr zero_le_one) (ha.2.trans hp.2))⟩

theorem absorb {q p : ℝ} (hq : 1 < q) (hp : 1 < p)
    (hd : (p^2-1)*|negative q-negative p| < 1) :
    |q-p| ≤ (p^2-1)^2*|negative q-negative p| := by
  have hq' := one_lt_pow₀ hq (by decide : 2 ≠ 0)
  have hp' := one_lt_pow₀ hp (by decide : 2 ≠ 0)
  have h := passage_stable hq' hp'
  have hd' : (q^2-p^2)*((p^2-1)*|negative q-negative p|) ≤ |q^2-p^2| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (sub_nonneg.mpr hp'.le) (abs_nonneg _))).trans
      (mul_le_of_le_one_right (abs_nonneg _) hd.le)
  have he : |q-p| ≤ |q^2-p^2| := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (by linarith : 0 < q+p)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  unfold negative at hd' ⊢
  linarith only [hd',he,h,abs_nonneg (q-p)]

theorem negative_range {y : ℝ} (hy : y < 0) :
    ∃! q : ℝ, 1 < q ∧ negative q = y := by
  let f (x : ℝ) := 27*x^2+4*y*(1-x^2)^3
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < 0 := by dsimp [f]; linarith
  have h1 : 0 < f 1 := by norm_num [f]
  obtain ⟨x,⟨hx,hh⟩,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨h0.le,h1.le⟩)
  have ha : 0 < x := hx.lt_of_ne (by rintro rfl; exact h0.ne he)
  have hb : x < 1 := hh.lt_of_ne (by rintro rfl; exact h1.ne' he)
  have hq := (one_lt_div ha).mpr hb
  have hr : negative (1/x) = y := by
    have hg := sub_pos.mpr (one_lt_pow₀ hq (by decide : 2 ≠ 0))
    rw [negative,Cuts.passage,div_eq_iff (by positivity)]
    field_simp
    unfold f at he
    linarith only [he]
  refine ⟨_,⟨hq,hr⟩,fun p hp => ?_⟩
  exact (recovered hp.1).symm.trans ((congrArg (Function.invFunOn negative (Ioi 1))
    (hp.2.trans hr.symm)).trans (recovered hq))

end
end Tidal.Spectral
