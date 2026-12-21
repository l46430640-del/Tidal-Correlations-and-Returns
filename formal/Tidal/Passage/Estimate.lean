import Tidal.Passage.Coefficients
import Tidal.Passage.Functions

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}
open Rigidity

def energy (o : Orbit) (t : ℝ) := a₀ o t/(3*o.e t^2)
def fraction (o : Orbit) (t : ℝ) := |cross o t|/amp o t
def cal (o : Orbit) (t : ℝ) := (energy o t-1)/(2*localRatio o t*fraction o t)

namespace Site
variable (h : Site a i t)
include h

theorem amp_pos : 0 < amp a.o t := mul_pos (mul_pos (a.o.hpos h.active) h.wave) h.unit

theorem fraction : |fraction a.o t-1| ≤ 3*err a i := by
  rw [Passage.fraction,div_sub_one h.amp_pos.ne',abs_div,abs_of_pos h.amp_pos,div_le_iff₀ h.amp_pos]
  exact h.odd_error

theorem fraction_pos : 1/2 ≤ Passage.fraction a.o t := by
  linarith only [h.late,(abs_le.mp h.fraction).1]

theorem strength :
    |energy a.o t-mag (localRatio a.o t)| ≤ 4*err a i*localRatio a.o t^2 := by
  have he := h.wave
  rw [energy,mag,localRatio,div_pow,sq_sqrt he.le,
    show a₀ a.o t/(3*a.o.e t^2)-(4*(a.o.h t^2/a.o.e t)-1)/3 =
      (a₀ a.o t - (4*a.o.h t^2*a.o.e t-a.o.e t^2))/(3*a.o.e t^2) by field_simp,
    abs_div,abs_of_pos (by positivity : 0 < 3*a.o.e t^2),div_le_iff₀ (by positivity)]
  refine h.even_error.trans_eq ?_
  field_simp
  ring

theorem ratio_error :
    |energy a.o t-magnetic (Q a i)| ≤ 28*err a i*ratio a i^2 := by
  have hr := zero_lt_one.trans (one a i)
  have hp := zero_lt_one.trans_le h.ge
  have hd := err_pos a i
  have hj := h.bracket.2
  rw [magnetic_eq]
  refine (abs_sub_le _ (mag (localRatio a.o t)) _).trans ?_
  rw [mag_diff,abs_of_pos (add_pos hp hr)]
  linarith only [h.strength,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hj 2) hd.le,
    mul_le_mul h.size_ratio (show localRatio a.o t+ratio a i ≤ 3*ratio a i by linarith)
      (add_pos hp hr).le (by positivity)]

theorem mixed :
    |cal a.o t-Passage.scalar (Q a i)| ≤ 20*err a i*ratio a i := by
  have hd := err_pos a i
  rw [Passage.scalar_eq]
  refine (abs_sub_le _ (mix (localRatio a.o t)) _).trans ?_
  have hs : |cal a.o t-mix (localRatio a.o t)| ≤ 8*err a i*localRatio a.o t :=
    mixed_error h.ge h.fraction_pos h.fraction h.strength
  linarith only [hs,mix_diff h.ge (one a i).le,h.size_ratio,
    mul_le_mul_of_nonneg_left h.bracket.2 hd.le]

end Site

end
end Tidal.Passage
