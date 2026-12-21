import Tidal.Track.Geometry

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

variable {δ G A W r a b t H L : ℝ}

structure Corridor (δ G A W r a b H L : ℝ) : Prop where
  left : Inside δ G A W r a
  right : Inside δ G A W (r-1) b
  rate : 3 ≤ r
  pos : 0 < δ
  intercept : |H-W| ≤ buffer δ G * A
  shift : |L| ≤ buffer δ G * A

namespace Corridor
variable (h : Corridor δ G A W r a b H L)
include h

theorem before : margin δ G * a ≤ -(L - (H - r*a)) := by
  linarith [margin_mul h.pos h.left.stop,h.left.active,(abs_le.mp h.intercept).1,
    (abs_le.mp h.shift).2,mul_pos (buffer_pos h.pos G) h.left.positive]

theorem after : margin δ G * b ≤ L - (H - r*b) := by
  linarith [margin_mul h.pos h.right.stop,h.right.inactive,(abs_le.mp h.intercept).2,
    (abs_le.mp h.shift).1,mul_pos (buffer_pos h.pos G) h.left.positive]

theorem inactive (ht : t ∈ Icc a b) :
    H - r*t ≤ t - margin δ G*t ∧ L + (L - (H - r*t)) ≤ t - margin δ G*t := by
  have hm := margin_mul h.pos (ht.2.trans h.right.stop)
  have hp := mul_pos (buffer_pos h.pos G) h.left.positive
  have h₁ := mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ r by linarith [h.rate])
  have h₂ := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ r-1 by linarith [h.rate])
  obtain ⟨he,hf⟩ := abs_le.mp h.intercept
  obtain ⟨_,hg⟩ := abs_le.mp h.shift
  constructor
  · linarith [h.left.inactive,ht.1]
  · linarith [h.right.active]

theorem decays {d : ℝ} (ht : t ∈ Icc a b) (hd : d ≤ -δ*A) :
    d ≤ -margin δ G * t := by
  linarith [margin_mul h.pos (ht.2.trans h.right.stop),
    mul_le_mul_of_nonneg_right (buffer_le δ G) h.left.positive.le,
    mul_pos (buffer_pos h.pos G) h.left.positive]

end Corridor

end
end Tidal.Track
