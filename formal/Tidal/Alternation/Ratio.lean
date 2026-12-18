import Tidal.Alternation.Trial

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

/-- The same three terms are used before and after the two digits. -/
def mix (F : ℝ → ℝ → ℝ) (x : ℝ) :=
  248*F (1/3) x - 18*F 0 x - 57*F (2/3) x

theorem sandwich {x : ℝ} (hx : x ∈ I) : mix trial x ∈ Icc (80:ℝ) 248 := by
  have hp := hx.1
  have he := hx.2
  have h1 : 9/14 ≤ trial (1/3) x := by
    unfold trial
    field_simp
    nlinarith
  have h4 := ((trial_test (by norm_num : (0:ℝ) ≤ 0)).unit hx).2
  have h5 := ((trial_test (by norm_num : (0:ℝ) ≤ 2/3)).unit hx).2
  have h6 := ((trial_test (by norm_num : (0:ℝ) ≤ 1/3)).unit hx).2
  unfold mix
  constructor
  · linarith only [h1,h4,h5]
  linarith only [h6,((trial_test (by norm_num : (0:ℝ) ≤ 0)).unit hx).1,
    ((trial_test (by norm_num : (0:ℝ) ≤ 2/3)).unit hx).1]

-- Put x=u/(1+2u). Clearing the positive denominators leaves only
-- nonnegative coefficients on each side.
set_option maxHeartbeats 1000000 in
private theorem bounds_at {u : ℝ} (hu : 0 ≤ u) :
    let x := u/(1+2*u)
    mix action x ∈ Icc (0.39557 * mix trial x) (0.39560 * mix trial x) := by
  dsimp only [mix,trial,action]
  constructor <;> field_simp <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem ratio {x : ℝ} (hx : x ∈ J) (hb : bit x = true) :
    mix action x ∈ Icc (0.39557 * mix trial x) (0.39560 * mix trial x) := by
  have hm : x < median := of_decide_eq_true hb
  have hp : 0 < 1-2*x := by
    unfold median at hm
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he : x/(1-2*x)/(1+2*(x/(1-2*x))) = x := by
    have := hx.1
    rw [div_eq_iff (by positivity),div_eq_iff hp.ne',mul_assoc x,add_mul,
      mul_assoc 2,div_mul_cancel₀ _ hp.ne']
    ring
  simpa only [he] using bounds_at (div_nonneg hx.1.le hp.le)

end
end Tidal.Alternation
