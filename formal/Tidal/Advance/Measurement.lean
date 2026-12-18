import Tidal.Advance.Family
import Tidal.Tube.Relative

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data

/-! Noise is allowed in the raw height. At each era either sensor
can be used, with no upper bound on the magnitude it measures. -/

open Tube

variable {x A C ε : ℝ} {M r : ℕ → ℝ}

namespace Logbook
variable (b : Logbook A C x)

def Reported (i : ℕ) (ε z : ℝ) :=
  (∃ p, |p-b.P i| ≤ ε*b.P i ∧ z = phaseP p) ∨
  (∃ e, |e-b.E i| ≤ ε*b.E i ∧ z = phaseE e)

theorem corrected {i : ℕ} {z : ℝ} (he : 0 ≤ ε) (hl : ε ≤ 1/10)
    (hp : |b.P i+Pencil.hit ((1+gaussMap^[i] x)^2)| ≤ ε/10)
    (hq : |b.E i-Pencil.era ((1+gaussMap^[i] x)^2)| ≤ ε/10) (hr : b.Reported i ε z) :
    |z-gaussMap^[i] x| ≤ 3/2*ε*gaussMap^[i] x := by
  have hv := (b.chain.point.iter i).1
  rcases hr with ⟨p,hh,rfl⟩|⟨e,hh,rfl⟩
  · exact phaseP_error hv he hl (by rwa [Tube.P,sub_neg_eq_add]) hh
  exact phaseE_error hv he hl hq hh

theorem accurate {M r : ℕ → ℝ} (hm : Watch.Precision M)
    (hp : ∀ᶠ i in atTop, |b.P i+Pencil.hit ((1+gaussMap^[i] x)^2)| ≤ exp (-M i)/10)
    (he : ∀ᶠ i in atTop, |b.E i-Pencil.era ((1+gaussMap^[i] x)^2)| ≤ exp (-M i)/10)
    (hr : ∀ᶠ i in atTop, b.Reported i (exp (-M i)) (r i)) : Watch.Accurate x M r := by
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm.top)
  filter_upwards [hp,he,hr,ht.eventually_le_const (by norm_num : (0:ℝ)<1/10)]
    with i hi hj hq hu
  exact (b.corrected (exp_pos _).le hu hi hj hq).trans
    (mul_le_of_le_one_right (by positivity) (b.chain.point.iter i).1.2.le)

theorem decimal_accuracy (hr : ∀ᶠ i in atTop, b.Reported i (1/10^(i+1)) (r i)) :
    Watch.Accurate x Watch.decimal r :=
  b.accurate Watch.decimal_precision b.early_error b.late_error
    (hr.mono fun i hi => by rwa [Watch.decimal_radius])

theorem fine_accuracy {a : ℝ} {S : Set ℝ} (hs : Watch.Regular S) (hx : x ∈ S)
    (ha : 0 < a) (hu : a < h) (hm : Watch.Precision M)
    (hl : ∀ᶠ i in atTop, M i ≤ exp (a*(i+1:ℝ)))
    (hr : ∀ᶠ i in atTop, b.Reported i (exp (-M i)) (r i)) : Watch.Accurate x M r := by
  have hh : ∀ᶠ i in atTop, Timing.precision a i / 10 ≤ exp (-M i)/10 :=
    hl.mono fun _ hi => div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hi)) (by norm_num)
  refine b.accurate hm ?_ ?_ hr
  · filter_upwards [b.chain.precise hs hx ha hu b.early_precision,hh] with i hp hi using hp.trans hi
  filter_upwards [b.chain.precise hs hx ha hu b.late_precision,hh] with i he hi using he.trans hi

end Logbook

end
end Tidal.Letter
