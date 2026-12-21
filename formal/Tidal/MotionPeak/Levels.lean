import Tidal.MotionPeak.Accuracy
import Tidal.Summits.Threshold

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {β η A : ℝ}
open Tides Sharp

theorem increasing {x y : ℝ} (hx : 1 < x) (hy : x < y) :
    Passage.scalar x < Passage.scalar y := by
  let r (x : ℝ) := (x+1/x)/2
  have hp := zero_lt_one.trans hx
  have hq := hp.trans hy
  have he (w : ℝ) (hw : 0 < w) : Passage.scalar w = Passage.mix (r w) := by
    unfold r
    rw [Passage.scalar,Passage.mix]
    field_simp
    ring
  have hl : r x < r y := by
    rw [← sub_pos,show r y-r x = (y-x)*(x*y-1)/(2*x*y) by unfold r;field_simp;ring]
    exact div_pos (mul_pos (sub_pos.mpr hy) (sub_pos.mpr (one_lt_mul_of_lt_of_le hx
      (hx.trans hy).le))) (by positivity)
  rw [he x hp,he y hq,Passage.mix,Passage.mix]
  have hr : 0 < r x := by unfold r; positivity
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (sub_lt_sub hl (one_div_lt_one_div_of_lt hr hl)) two_pos) (by norm_num)

theorem below {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    Passage.scalar x < Passage.scalar y ↔ x < y :=
  ⟨fun h => lt_of_not_ge fun he => he.eq_or_lt.elim
    (fun e => h.ne (congrArg _ e.symm)) (fun hp => h.not_ge (increasing hy hp).le),increasing hx⟩

theorem thresholds (h : 0 < scalar o t θ) :
    (scalar o t θ < 3/10 ↔ decode o t θ < 2) ∧
    (scalar o t θ < 1/(9*√2) ↔ decode o t θ^2 < 2) := by
  obtain ⟨hp,he,_⟩ := identities h
  have hv : 1 < √2 := (lt_sqrt zero_le_one).mpr (by norm_num)
  have hs : Passage.scalar (√2) = 1/(9*√2) := by
    have hm := zero_lt_one.trans hv
    have h2 := sq_sqrt (zero_le_two : (0:ℝ) ≤ 2)
    rw [Passage.scalar]
    field_simp
    nlinarith [congrArg (·^2) h2]
  rw [← he,← hs,show 3/10 = Passage.scalar 2 by norm_num [Passage.scalar],
    below hp one_lt_two,below hp hv,lt_sqrt (zero_lt_one.trans hp).le]
  exact ⟨Iff.rfl,Iff.rfl⟩

end
end Tidal.MotionPeak
