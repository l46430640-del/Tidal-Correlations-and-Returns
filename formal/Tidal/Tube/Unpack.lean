import Tidal.Tube.Condition

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Every positive early height has a phase, which may exceed one.
There is no truncation of the measured heights near either endpoint. -/

def phaseP (p : ℝ) := Function.invFunOn Spectral.negative (Ioi 1) (-p) - 1

variable {p x : ℝ}

theorem specification (hp : 0 < p) :
    1 < 1+phaseP p ∧ Spectral.negative (1+phaseP p) = -p := by
  obtain ⟨q,⟨hq,hh⟩,_⟩ := Spectral.negative_range (neg_neg_of_pos hp)
  rw [phaseP,add_sub_cancel,← hh,Spectral.recovered hq]
  exact ⟨hq,rfl⟩

theorem unpack (hp : 0 < p) : P (phaseP p) = p :=
  neg_eq_iff_eq_neg.mpr (specification hp).2

theorem controlled (hp : 0 < p) (hx : x ∈ J) (he : |p-P x| ≤ 1) :
    |phaseP p-x| ≤ |p-P x| := by
  have hy : 0 < phaseP p := by linarith only [(specification hp).1]
  have hr := fractional products.1 hx.1 hy
  rw [unpack hp] at hr
  have h : 1 ≤ p := by linarith only [he,neg_le_abs (p-P x),P_ge hx]
  exact (le_mul_of_one_le_right (abs_nonneg _) h).trans
    (hr.trans (mul_le_of_le_one_left (abs_nonneg _) hx.2.le))

open Letter

theorem early_follows {A C : ℝ} (b : Logbook A C x) :
    Ranks.Follows x (phaseP ∘ b.P) := by
  apply squeeze_zero_norm' _ decay
  filter_upwards [b.early_error] with i hi
  rw [Real.norm_eq_abs,Function.comp_apply]
  have h : |b.P i-P (gaussMap^[i] x)| ≤ exp (-Watch.decimal i)/10 := by
    rwa [P,sub_neg_eq_add]
  have hu : exp (-Watch.decimal i) ≤ 1 := by
    rw [Watch.decimal_radius]
    exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  exact (controlled (b.P_pos i) (b.chain.point.iter i).1 (h.trans (by linarith))).trans
    (by linarith only [h,exp_pos (-Watch.decimal i)])

end
end Tidal.Tube
