import Tidal.Tube.Readings

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Inside a unit tolerance the two heights are comparable.
These estimates apply to ideal and measured heights alike. -/

variable {p e p' e' δ : ℝ}

theorem large (hp : 1 ≤ p) (he : 1 < e) : 1 ≤ root p e := by
  have ht := one_pos.trans_le hp
  have hv := one_pos.trans he
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by unfold root; positivity)
  rw [one_pow,cube ht.le hv.le]
  linarith only [one_le_mul_of_one_le_of_one_le hp he.le]

theorem together (hp : 1 ≤ p) (he : 1 < e) (h : |residual p e| ≤ 1) :
    e ≤ p ∧ p ≤ 8*e := by
  obtain ⟨hu,hi⟩ := recover he
  have ht := (conditioning (one_pos.trans_le hp).le (one_pos.trans he) (Ioo_subset_Ioc_self hu) hi).1
  have hm := mul_le_mul_of_nonneg_right hu.2.le (one_pos.trans he).le
  constructor
  · have ha := (abs_le.mp h).1
    unfold Calibration.residual at ha
    linarith only [ha,large hp he]
  linarith only [ht,h,hm,le_abs_self (p-inferred e*e),he]

theorem denominator (he : 1 < e) (h : e ≤ p) : 9/4*e ≤ root p e^2 := by
  have hp := one_pos.trans_le (he.le.trans h)
  have ha := one_pos.trans he
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sq_nonneg _)
  have ht := pow_le_pow_right₀ (large (he.le.trans h) he) (by decide : 3 ≤ 4)
  rw [cube hp.le ha.le] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right h ha.le,sq_nonneg e]

theorem ordered (he : 1 < e) (h : e ≤ p) (hl : p ≤ p') :
    residual p e ≤ residual p' e := by
  have ht := one_pos.trans he
  have hp := ht.trans_le h
  have hp' := hp.trans_le hl
  let u := root p e
  let v := root p' e
  have hm : u ≤ v := by unfold u v root; gcongr
  have hv : 0 < u := by unfold u root; positivity
  have hw : 27/4*e ≤ v^2+v*u+u^2 := by
    have hh : 9/4*e ≤ u^2 := denominator he h
    nlinarith only [hh,hm,hv]
  have ha : (v-u)*(v^2+v*u+u^2) = (p'-p)*(27/4*e) := by
    unfold v u
    linear_combination cube hp'.le ht.le - cube hp.le ht.le
  have hd : v-u ≤ p'-p := by
    apply le_of_mul_le_mul_right _ (show 0 < 27/4*e by positivity)
    exact (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hm)).trans_eq ha
  unfold u v at hd
  unfold Calibration.residual
  linarith

theorem sensitivity (hp : 1 ≤ p) (he : 1 < e) (hf : |residual p e| ≤ 1)
    (hp' : 1 ≤ p') (he' : 1 < e') (hd : δ ≤ 1)
    (hx : |p-p'| ≤ δ) (hy : |e-e'| ≤ δ) : |residual p e-residual p' e'| ≤ 32*δ := by
  have hδ := (abs_nonneg _).trans hx
  obtain ⟨h,hb⟩ := together hp he hf
  have ht := one_pos.trans he
  have ht' := one_pos.trans he'
  have hv := one_pos.trans_le hp
  have hw := one_pos.trans_le hp'
  have hh : p' ≤ 9*e := by linarith only [hb,(abs_le.mp hx).1,he,hd]
  have hk : |p*e-p'*e'| ≤ δ*(10*e) := by
    rw [show p*e-p'*e' = (p-p')*e+(e-e')*p' by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hw]
    linarith only [mul_le_mul_of_nonneg_right hx ht.le,mul_le_mul hy hh hw.le hδ]
  let u := root p e
  let v := root p' e'
  have hu : 0 < u := by unfold u root; positivity
  have hu' : 0 < v := by unfold v root; positivity
  have hm : 9/4*e ≤ u^2+u*v+v^2 :=
    (denominator he h).trans (le_trans (le_add_of_nonneg_right (mul_pos hu hu').le)
      (le_add_of_nonneg_right (sq_nonneg _)))
  have hq : (u-v)*(u^2+u*v+v^2) = 27/4 * (p*e-p'*e') := by
    unfold u v
    linear_combination cube hv.le ht.le - cube hw.le ht'.le
  have hs : |u-v| ≤ 30*δ := by
    replace hq := congrArg abs hq
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < u^2+u*v+v^2),
      abs_of_pos (by norm_num : (0:ℝ)<27/4)] at hq
    apply le_of_mul_le_mul_right _ ht
    linarith only [hk,hq,mul_le_mul_of_nonneg_left hm (abs_nonneg (u-v))]
  unfold u v at hs
  unfold Calibration.residual
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy,abs_le.mp hs]

end
end Tidal.Tube
