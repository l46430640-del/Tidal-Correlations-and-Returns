import Tidal.Data.Slice

open Set Filter Topology Real
namespace Tidal.Data
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Two closed arcs in a single period. The quotient length density
is constant on the common initial slice. -/

open MeasureTheory Flux

def first (d : ℝ) := Icc d (π-d)
def second (d : ℝ) := Icc (π+d) (2*π-d)
def margin (d : ℝ) := sin d/4

structure Arcs (δ d : ℝ) : Prop where
  pos : 0 < d
  short : d < π/2
  gap : 2*d < δ*π

variable {δ d x : ℝ}

theorem arcs (hd : 0 < δ) : ∃ d, Arcs δ d := by
  have := pi_pos
  obtain ⟨d,h1,h2⟩ := exists_between (show (0:ℝ) < min (π/2) (δ*π/2) by positivity)
  exact ⟨d,h1,lt_of_lt_of_le h2 (min_le_left _ _),by linarith [h2.trans_le (min_le_right _ _)]⟩

namespace Arcs
variable (h : Arcs δ d)
include h

theorem buffer : 0 < margin d :=
  div_pos (sin_pos_of_pos_of_lt_pi h.pos (by linarith [h.short,pi_pos])) (by norm_num)

theorem disjoint : Disjoint (first d) (second d) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  linarith [hx.2,hy.1,h.pos]

theorem inside : first d ∪ second d ⊆ Ioo 0 (2*π) := by
  rintro x (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith [h.pos,pi_pos]

theorem length (u : Base) :
    (1-δ)*width u*volume.real (Icc 0 (2*π)) <
      width u*volume.real (first d ∪ second d) := by
  rw [measureReal_union h.disjoint (show MeasurableSet (second d) from measurableSet_Icc)
    (by unfold first; rw [volume_Icc]; finiteness) (by unfold second; rw [volume_Icc]; finiteness)]
  unfold first second
  rw [volume_real_Icc,volume_real_Icc,volume_real_Icc,
    max_eq_left (by linarith [pi_pos] : 0 ≤ 2*π-0),
    max_eq_left (by linarith [h.short] : 0 ≤ π-d-d),
    max_eq_left (by linarith [h.short] : 0 ≤ 2*π-d-(π+d))]
  linarith only [mul_lt_mul_of_pos_left h.gap (width_pos u)]

theorem upper (hx : x ∈ first d) : 4*margin d ≤ sin x := by
  rw [margin,mul_div_cancel₀ _ (by norm_num)]
  by_cases he : x ≤ π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.pos,pi_pos]) he hx.1
  · rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.pos,pi_pos]) (by linarith)
      (by linarith [hx.2])

theorem lower (hx : x ∈ second d) : sin x ≤ -4*margin d := by
  have he : x-π ∈ first d := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have := h.upper he
  rw [sin_sub_pi] at this
  linarith

theorem buffer_le : margin d ≤ 1/4 := by
  have := h.buffer
  unfold margin at *
  linarith [sin_le_one d]

end Arcs

end
end Tidal.Data
