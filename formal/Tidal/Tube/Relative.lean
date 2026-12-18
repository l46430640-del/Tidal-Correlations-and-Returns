import Tidal.Tube.Unpack

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Fractional rather than absolute errors on the raw crossings.
A perturbed late reading below the calibration range is clipped at
the boundary. There is no upper limit on the allowed true height. -/

def phaseE (e : ℝ) := if 1 < e then Ranks.decode e else 1

theorem decodeE (e : ℝ) : 0 < phaseE e ∧ E (phaseE e) = max 1 e := by
  by_cases h : 1 < e
  · rw [phaseE,if_pos h,max_eq_right h.le]
    exact ⟨(Ranks.decoded h).1.1,(Ranks.decoded h).2⟩
  rw [phaseE,if_neg h,max_eq_left (le_of_not_gt h)]
  norm_num [E,era]

variable {p q δ x : ℝ}

theorem noise_bound {v : ℝ} (hv : 1 ≤ v) (hd : 0 ≤ δ) (hu : δ ≤ 1/10)
    (he : |p-v| ≤ δ/10) (hr : |q-p| ≤ δ*p) :
    0 < q ∧ |q-v| ≤ 3/2*δ*q := by
  have ha : 1/2 ≤ p := by linarith only [hv,hu,(abs_le.mp he).1]
  have hb : 9/10*p ≤ q := by
    linarith only [mul_le_mul_of_nonneg_right hu (by linarith only [ha] : 0 ≤ p),
      (abs_le.mp hr).1]
  refine ⟨by linarith only [ha,hb],?_⟩
  linarith only [abs_sub_le q p v,he,hr,mul_le_mul_of_nonneg_left hb hd,
    mul_le_mul_of_nonneg_left ha hd,hd]

theorem phaseP_error (hx : x ∈ J) (hd : 0 ≤ δ) (hu : δ ≤ 1/10)
    (he : |p-P x| ≤ δ/10) (hr : |q-p| ≤ δ*p) :
    |phaseP q-x| ≤ 3/2*δ*x := by
  obtain ⟨hq,hh⟩ := noise_bound (by linarith only [P_ge hx]) hd hu he hr
  have hp : 0 < phaseP q := by linarith only [(specification hq).1]
  have h := fractional products.1 hx.1 hp
  rw [unpack hq] at h
  apply le_of_mul_le_mul_right _ hq
  linarith only [h,mul_le_mul_of_nonneg_left hh hx.1.le]

theorem phaseE_error (hx : x ∈ J) (hd : 0 ≤ δ) (hu : δ ≤ 1/10)
    (he : |p-E x| ≤ δ/10) (hr : |q-p| ≤ δ*p) :
    |phaseE q-x| ≤ 3/2*δ*x := by
  have hv := E_gt hx
  obtain ⟨hq,hh⟩ := noise_bound hv.le hd hu he hr
  have hl : |max 1 q-E x| ≤ 3/2*δ*max 1 q := by
    have hb := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) q) (by positivity : 0 ≤ 3/2*δ)
    rcases le_total q 1 with h|h
    · rw [max_eq_left h] at hb ⊢
      rw [abs_of_neg (sub_neg.mpr hv)]
      linarith only [hb,(abs_le.mp hh).1,h]
    rwa [max_eq_right h]
  have h := fractional products.2 hx.1 (decodeE q).1
  rw [(decodeE q).2] at h
  apply le_of_mul_le_mul_right _ (hq.trans_le (le_max_right 1 q))
  linarith only [h,mul_le_mul_of_nonneg_left hl hx.1.le]

end
end Tidal.Tube
