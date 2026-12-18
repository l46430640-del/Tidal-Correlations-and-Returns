import Tidal.Recurrence.Rate

open Set Filter Topology Real
namespace Tidal.Recurrence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped Classical ENNReal

/-! In the interior of the strip, an upper Lipschitz estimate suffices.
A lower estimate must hold for all readings, even near the cubic pole. -/

variable {w f : ℕ → ℝ} {p : Pair}

structure Detector (p : Pair) (f : ℕ → ℝ) : Prop where
  lower : ∀ᶠ i in atTop, gap p i ≤ |f i|
  upper : ∃ M > 0, ∀ᶠ i in atTop, moves i i p ∈ zone (1/8) → |f i| ≤ M*gap p i

namespace Detector
variable (h : Detector p f)
include h

theorem law (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (tr : Trial w p) :
    (∃ᶠ i in atTop, |f i| ≤ w i) ↔ ¬Summable w := by
  constructor
  · intro hits hs
    obtain ⟨i,hi,he,hb⟩ := (hits.and_eventually (h.lower.and (tr.far hs))).exists
    exact hb.not_ge (he.trans hi)
  intro hd
  obtain ⟨M,hm,hu⟩ := h.upper
  let c := min (1/8:ℝ) (1/M)
  have hc : 0 < c := by unfold c; positivity
  apply ((tr.near hd c hc).and_eventually hu).mono
  rintro i ⟨hi,hf⟩
  have hs : c*w i ≤ 1/8 := (mul_le_of_le_one_right hc.le (hw i).2).trans (min_le_left _ _)
  refine (hf (zone_mono hs hi)).trans ?_
  have hv : gap p i ≤ 1/M*w i :=
    le_trans hi.2 (mul_le_mul_of_nonneg_right (min_le_right _ _) (hw i).1)
  linarith only [mul_le_mul_of_nonneg_left hv hm.le,
    congrArg (fun a => a*w i) (mul_one_div_cancel hm.ne')]

theorem threshold (hp : Typical p) {a : ℝ} (ha : 0 ≤ a) :
    (∃ᶠ i in atTop, |f i| ≤ power a i) ↔ a ≤ 1 := by
  rw [h.law (power_mem ha) (hp.powers a),power_sum,not_lt]

theorem arbitrarily_close (hp : Typical p) {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ i : ℕ in atTop, (i+1:ℝ)*|f i| < ε := by
  obtain ⟨M,hm,hu⟩ := h.upper
  let c := min (1/8:ℝ) (ε/(2*M))
  have hc : 0 < c := by unfold c; positivity
  have hv : c*(2*M) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply (((hp.powers 1).near (by simp [power_sum]) c hc).and_eventually hu).mono
  rintro i ⟨hi,hf⟩
  have hs := (mul_le_of_le_one_right hc.le (power_mem zero_le_one i).2).trans
    (show c ≤ 1/8 from min_le_left _ _)
  have hq : gap p i ≤ c*power 1 i := hi.2
  rw [power,Real.rpow_one,mul_one_div,le_div_iff₀ (by positivity)] at hq
  have hb := hf (zone_mono hs hi)
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (i+1:ℝ)),
    mul_le_mul_of_nonneg_left hq hm.le,hv,he]

end Detector

end
end Tidal.Recurrence
