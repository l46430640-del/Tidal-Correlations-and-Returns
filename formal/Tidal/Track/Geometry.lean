import Tidal.Strip.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

variable {δ G A W r a b t H L : ℝ}

def cap (G : ℝ) := |G| + 2
def buffer (δ G : ℝ) := min (δ / 8) (1 / (16 * cap G))
def margin (δ G : ℝ) := buffer δ G / cap G

theorem one_cap (G : ℝ) : 1 ≤ cap G := by unfold cap; linarith [abs_nonneg G]
theorem cap_pos (G : ℝ) : 0 < cap G := zero_lt_one.trans_le (one_cap G)
theorem cap_ge (G : ℝ) : G + 1 ≤ cap G := by unfold cap; linarith [le_abs_self G]

theorem buffer_pos (h : 0 < δ) (G : ℝ) : 0 < buffer δ G :=
  lt_min (by positivity) (one_div_pos.mpr (mul_pos (by norm_num) (cap_pos G)))

theorem margin_pos (h : 0 < δ) (G : ℝ) : 0 < margin δ G :=
  div_pos (buffer_pos h G) (cap_pos G)

theorem buffer_le (δ G : ℝ) : 8 * buffer δ G ≤ δ := by
  linarith [show buffer δ G ≤ δ / 8 from min_le_left _ _]

theorem margin_le (h : 0 < δ) (G : ℝ) : margin δ G ≤ δ := by
  exact (div_le_self (buffer_pos h G).le (one_cap G)).trans (by
    linarith [buffer_le δ G,buffer_pos h G])

theorem margin_mul (h : 0 < δ) (ht : t ≤ cap G * A) :
    margin δ G * t ≤ buffer δ G * A :=
  (mul_le_mul_of_nonneg_left ht (margin_pos h G).le).trans_eq
    (by rw [margin,← mul_assoc,div_mul_cancel₀ _ (cap_pos G).ne'])

/-- The nominal centres are W/r and W/(r-1). The same formula is
used even after the final active reflection. -/
def middle (W r : ℝ) := (W/r + W/(r-1))/2

structure Inside (δ G A W r a : ℝ) : Prop where
  positive : 0 < A
  lo : A ≤ W
  hi : W ≤ cap G * A
  start : A ≤ a
  stop : a ≤ cap G * A
  active : 8 * (buffer δ G * A) ≤ W - r*a
  inactive : 8 * (buffer δ G * A) ≤ a - (W - r*a)

theorem initial {g f : ℝ} (hA : 0 < A) (hg : 1 ≤ g) (hu : g ≤ G)
    (hf : δ*A ≤ -f) (hl : δ*A ≤ A+f) (hd : 0 < δ) :
    Inside δ G A (g*A-f) g A := by
  have hn := mul_pos hd hA
  have he := mul_le_mul_of_nonneg_right (buffer_le δ G) hA.le
  refine ⟨hA,?_,?_,le_rfl,le_mul_of_one_le_left hA.le (one_cap G),?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hg hA.le]
  · linarith [mul_le_mul_of_nonneg_right (cap_ge G) hA.le,mul_le_mul_of_nonneg_right hu hA.le]
  · linarith
  · linarith

namespace Inside
variable (h : Inside δ G A W r a)
include h

theorem lower (hδ : 0 < δ) (hs : 0 < t) (ht : t ≤ cap G) :
    8 * (buffer δ G * A) ≤ W / (2*t) := by
  have hb := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 16) (cap_pos G))).mp
    (show buffer δ G ≤ 1 / (16 * cap G) from min_le_right _ _)
  have hm := mul_le_mul_of_nonneg_left ht (buffer_pos hδ G).le
  apply (le_div_iff₀ (by positivity)).mpr
  have h₁ := mul_le_mul_of_nonneg_right hm h.positive.le
  have h₂ := mul_le_mul_of_nonneg_right hb h.positive.le
  linarith [h.lo]

theorem next (hd : 0 < δ) (hr : 3 ≤ r) (hu : r ≤ G) :
    Inside δ G A W (r-1) (middle W r) ∧ a ≤ middle W r := by
  have h₁ : 0 < r := by linarith
  have h₂ : 0 < r-1 := by linarith
  have hl := h.lower hd h₁ (by linarith [cap_ge G])
  have hh := h.lower hd h₂ (by linarith [cap_ge G])
  have he : W - (r-1)*middle W r = W/(2*r) := by
    unfold middle
    field_simp
    ring
  have hf : r*middle W r - W = W/(2*(r-1)) := by
    unfold middle
    field_simp
    ring
  have hb : a ≤ middle W r := by
    apply le_of_mul_le_mul_left _ h₁
    linarith [h.active,mul_pos (buffer_pos hd G) h.positive]
  refine ⟨⟨h.positive,h.lo,h.hi,h.start.trans hb,?_,?_,?_⟩,hb⟩
  · have hp := h.positive.trans_le h.lo
    have h₃ := (div_le_self hp.le (show 1 ≤ r by linarith))
    have h₄ := (div_le_self hp.le (show 1 ≤ r-1 by linarith))
    unfold middle
    linarith [h.hi]
  · linarith
  · linarith

end Inside

end
end Tidal.Track
