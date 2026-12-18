import Tidal.Calibration.Secant

open Set Filter Topology Real
namespace Tidal.Calibration
noncomputable section
open Tidal.Pencil
open scoped Classical

/-- Given P = -S_p and E = S_e. No incoming shape or inverse
calibration appears in this check. -/
def root (P E : ℝ) := 3 * (P*E/4)^(1/3:ℝ)
def residual (P E : ℝ) := P-E-root P E

variable {u P E : ℝ}

theorem cube (hp : 0 ≤ P) (he : 0 ≤ E) :
    root P E ^ 3 = 27/4 * P*E := by
  have h := rpow_inv_natCast_pow (show 0 ≤ P*E/4 by positivity) (by decide : 3 ≠ 0)
  norm_num [one_div] at h
  rw [root,mul_pow,h]
  ring

theorem graph (u : ℝ) : -hit u = u * era u := by unfold hit era; ring

theorem curve (hu : 1 < u) (he : era u = E) :
    (u*E-E)^3 = 27/4*(u*E)*E := by
  subst E
  have := sub_pos.mpr hu
  unfold era
  field_simp

theorem ideal (hu : 1 < u) : residual (-hit u) (era u) = 0 := by
  have hh := sub_pos.mpr hu
  have hp : 0 < u := one_pos.trans hu
  have he : 0 < era u := by unfold era; positivity
  rw [residual,graph,sub_eq_zero]
  apply (pow_left_inj₀ (by nlinarith : 0 ≤ u*era u-era u) (by unfold root; positivity)
    (by decide : 3 ≠ 0)).mp
  rw [cube (by positivity) he.le,curve hu rfl]

/-- For a fixed late reading E, the residual is equivalent to the
absolute error in predicting P. This stays uniform as E tends to infinity. -/
theorem conditioning (hp : 0 ≤ P) (hE : 0 < E)
    (hu : u ∈ Ioc (1:ℝ) 4) (he : era u = E) :
    |P-u*E|/4 ≤ |residual P E| ∧ |residual P E| ≤ |P-u*E| := by
  let a := root P E
  let b := u*E-E
  let d := a^2+a*b+b^2
  let c := 27/4*E
  have ha : 0 ≤ a := by unfold a root; positivity
  have hb : 0 < b := sub_pos.mpr (lt_mul_of_one_lt_left hE hu.1)
  have hd : b^2 ≤ d := by unfold d; nlinarith
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hc : 0 < c := by unfold c; positivity
  have hb' : b^3 = c*(u*E) := by rw [show b^3 = _ from curve hu.1 he]; unfold c; ring
  have ha' : a^3 = c*P := by rw [show a^3 = _ from cube hp hE.le]; unfold c; ring
  have hm : 4*c ≤ 3*b^2 := by
    apply le_of_mul_le_mul_right _ hb
    have hl : 4*b ≤ 3*(u*E) := by unfold b; nlinarith only [mul_le_mul_of_nonneg_right hu.2 hE.le]
    linarith only [mul_le_mul_of_nonneg_left hl hc.le,hb']
  have hw : 0 ≤ c/d ∧ c/d ≤ 3/4 :=
    ⟨(div_pos hc hd').le,(div_le_iff₀ hd').mpr (by linarith only [hm,hd])⟩
  have hs : a-b = c/d * (P-u*E) := by
    rw [div_mul_eq_mul_div,eq_div_iff hd'.ne']
    unfold d
    linear_combination ha' - hb'
  have ht : residual P E = (1-c/d)*(P-u*E) := by
    rw [sub_mul,← hs]
    unfold residual a b
    ring
  rw [ht,abs_mul,abs_of_nonneg (by linarith [hw.2] : 0 ≤ 1-c/d)]
  constructor <;> nlinarith only [hw.1,hw.2,abs_nonneg (P-u*E)]

end
end Tidal.Calibration
