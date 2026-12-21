import Tidal.Semicircle.Roots
import Tidal.Surge.Return
import Tidal.Passage.Slice

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

def shape (o : Orbit) (t : ℝ) := 2*upper o t/√(o.e t)

theorem positive_upper (ht : o.a ≤ t) : 0 < upper o t :=
  (o.npos ht).trans (roots ht).2.2.1

theorem shape_pos (ht : o.a ≤ t) : 0 < shape o t :=
  div_pos (mul_pos two_pos (positive_upper ht)) (sqrt_pos.mpr (Surge.positive ht))

theorem log_shape (ht : o.a ≤ t) :
    2*log (shape o t) = log (2*upper o t)-log (2*lower o t) ∧
      log (o.e t) = log (2*upper o t)+log (2*lower o t) := by
  have hp := positive_upper ht
  have hm := (roots ht).1
  have he := Surge.positive ht
  have hv : log (o.e t) = log (2*upper o t)+log (2*lower o t) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    linarith only [(roots ht).2.2.2.2]
  refine ⟨?_,hv⟩
  rw [shape,log_div (by positivity) (by positivity),log_sqrt he.le]
  linarith only [hv]

/-- The loss of wave energy bounds the total change of logarithmic
shape, also when the transverse eigenvalues nearly coalesce. -/
theorem cost (ht : o.a ≤ t) (hu : t ≤ u) :
    2*|log (shape o u)-log (shape o t)| ≤ log (o.e t)-log (o.e u) := by
  obtain ⟨hp,hm⟩ := monotone ht hu
  have h₁ := log_le_log (mul_pos two_pos (positive_upper (ht.trans hu)))
    (mul_le_mul_of_nonneg_left hp zero_le_two)
  have h₂ := log_le_log (mul_pos two_pos (roots (ht.trans hu)).1)
    (mul_le_mul_of_nonneg_left hm zero_le_two)
  obtain ⟨hs,hv⟩ := log_shape ht
  obtain ⟨he,hf⟩ := log_shape (ht.trans hu)
  rw [← abs_of_pos (two_pos : (0:ℝ) < 2),← abs_mul,abs_le]
  constructor <;> linarith only [hs,hv,he,hf,h₁,h₂]

theorem at_zero (w : Train) (i : ℕ) :
    shape w.o (w.z i) = Passage.Q w i := by
  rw [shape,upper,gap,Surge.height,sqrt_sq (w.vpos i).le]
  change 2*((w.H i+√(w.H i^2-w.v i^2))/2)/w.v i = 1/(w.v i/(w.H i+√(w.H i^2-w.v i^2)))
  rw [one_div,inv_div]
  ring

end
end Tidal.Semicircle
