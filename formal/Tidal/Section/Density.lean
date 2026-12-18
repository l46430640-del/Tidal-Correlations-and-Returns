import Tidal.Section.Transfer

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! The tail conditions with arbitrary common constants. There is
no test on any derivative of a return map. -/

def low (c t : ℝ) := c / (t*log t^3)
def margin (c t : ℝ) := c / log t^9

structure Crossing (c : ℝ) (x : State) : Prop where
  speed : low c (x 0) ≤ Flux.speed x
  side : tanh (Xi (x 0)/2) * gap x ≤ |State.h x-2*n x|
  left : margin c (x 0) ≤ |reading x-1|
  middle : margin c (x 0) ≤ |reading x-1/2|
  right : margin c (x 0) ≤ |reading x-cutLevel|

structure Density (c C : ℝ) (x : State) : Prop where
  time : 2 ≤ x 0
  density : low c (x 0) ≤ n x
  energy : State.h x ≤ C/x 0
  twist : |x 4| ≤ C*x 0*log (x 0)^3
  crossing : x 1 = 0 → Crossing c x

def region (c C : ℝ) := {x : State | ∀ t : ℝ, 0 ≤ t → Density c C (flow t x)}

def E (c C : ℝ) (u : Base) := Selection.datum u ⁻¹' region c C

def sheet (c C σ : ℝ) (u : Base) := E c C u ∩ Selection.datum u ⁻¹' Selection.side σ

variable {x : State} {u : Base} {c C l : ℝ}

theorem initial (hx : x ∈ region c C) : Density c C x := by
  simpa only [flow_zero] using hx 0 le_rfl

theorem include_domain (C : ℝ) : Selection.domain C ⊆ region (1/512) (8*C) := by
  intro x hx t ht
  obtain ⟨hT,h⟩ := hx t ht
  generalize flow t x = y at hT h ⊢
  have hp := zero_lt_one.trans h.time
  have hl := log_pos h.time
  have hlow : low (1/512) (y 0) ≤ Flux.lower (y 0) := by
    unfold low Flux.lower
    field_simp
    norm_num
  have hm : margin (1/512) (y 0) = clearance (y 0) := by
    unfold margin clearance
    field_simp
  refine ⟨hT,hlow.trans h.density,h.energy.trans ?_,h.twist,fun hz => ?_⟩
  · have hu := (hpos y).trans_le h.energy
    have : 0 < 4*C := by linarith [(lt_div_iff₀ hp).mp hu]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  obtain ⟨hv,hl',hm',hr,hs⟩ := h.crossing hz
  rw [show y 0/(2*log (y 0)^2) = Xi (y 0)/2 by unfold Xi; ring] at hs
  rw [← hm] at hl' hm' hr
  exact ⟨hlow.trans hv,hs,hl',hm',hr⟩

theorem low_pos (hc : 0 < c) {T : ℝ} (hT : 2 ≤ T) : 0 < low c T := by
  have h := one_lt_two.trans_le hT
  have := log_pos h
  have := zero_lt_one.trans h
  unfold low
  positivity

theorem speed_ne (hc : 0 < c) (hl : l ∈ E c C u) : u 1 ≠ 0 :=
  abs_pos.mp ((low_pos hc (initial hl).time).trans_le ((initial hl).crossing rfl).speed)

theorem launch (hc : 0 < c) (hl : l ∈ E c C u) :
    ∃ a, Selection.Launch a (Selection.datum u l) := by
  let x := Selection.datum u l
  have hx : Active x := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (speed_ne hc hl)) (sq_nonneg _)
  obtain ⟨o,h0,he⟩ := exists_orbit hx
  obtain ⟨z,hz,h⟩ := Orbit.sequence h0.le (show o.s 0 = 0 from by
    change chart o 0 1 = 0; rw [he]; rfl)
  exact ⟨⟨o,z,h⟩,h0,hz,he⟩

end
end Tidal.Section
