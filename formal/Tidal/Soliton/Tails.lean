import Tidal.Soliton.Uniform
import Tidal.Strip.Trace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {v : α × ℝ → X → ℂ} {s : Scale α} {a : α → ℝ}
variable {c : Bool} {δ : ℝ}

/-- Right (true) and left (false) asymptotes. -/
def face (c : Bool) (z : ℂ) := if c then z else -z

theorem Thin.face_roof {z : ℂ} (h : Thin z) (c : Bool) :
    ‖roof z - face c z‖ ≤ Real.exp (-2*(face c z).re) := by
  cases c
  · simpa [face] using h.roof_left
  · exact h.roof_right

theorem Thin.face_tilt {z : ℂ} (h : Thin z) (c : Bool) :
    ‖tilt z - face c 1‖ ≤ 2 * Real.exp (-2*(face c z).re) := by
  cases c
  · simpa [face] using h.tilt_left
  · exact h.tilt_right

theorem face_control (hf : Control B R f) (c : Bool) :
    Control B R (fun z x => face c (f z x)) := by
  cases c
  · exact hf.neg
  · exact hf

structure Tail (B : Band α) (f : α × ℝ → X → ℂ) (a : α → ℝ) (c : Bool) (δ : ℝ) : Prop where
  mem : ∀ᶠ i in B.base.l, a i ∈ B.times i
  pos : 0 < δ
  gap : ∀ᶠ i in B.base.l, δ * a i ≤ (face c (f (i,a i) 0)).re

namespace Tail
variable (t : Tail B f a c δ) (hf : Control B R f)
include t

omit [NormedSpace ℂ X] in
theorem late : Late B.base a := B.late.pull (Band.at_time t.mem)

include hf

theorem tiny : Tiny (B.base.space X) (fun z => a z.1)
    (fun z => Real.exp (-2*(face c (f (z.1,a z.1) z.2)).re)) := by
  have hp := t.pos
  have h := (face_control hf c).at_time t.mem
  refine ⟨δ,hp,?_⟩
  filter_upwards [Scale.lift X t.gap,h.tame.variation 0,
    Scale.lift X (t.late.top.eventually (eventually_ge_atTop (2/δ)))] with z hz he ha
  rw [Scale.zero] at he
  have hr := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re] at hr
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  linarith [(abs_le.mp hr).1,(div_le_iff₀ hp).mp ha]

theorem roof_error : Accurate B.base R a (fun i x => roof (f (i,a i) x))
    (fun i x => face c (f (i,a i) x)) := by
  apply Accurate.size ((roof_control hf).at_time t.mem) ((face_control hf c).at_time t.mem)
  apply (t.tiny hf).mono
  filter_upwards [((Band.at_time t.mem).space X).tends.eventually (thin hf)] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hz.face_roof c

theorem tilt_error : Accurate B.base R a (fun i x => tilt (f (i,a i) x))
    (fun _ _ => face c 1) := by
  apply Accurate.size ((tilt_control hf).at_time t.mem)
    (Datum.const (c := face c 1) (by cases c <;> simp [face]))
  apply (t.tiny hf).product (t.late.space X) (Bounds.Bounded.const _ (2:ℝ))
  filter_upwards [((Band.at_time t.mem).space X).tends.eventually (thin hf)] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    mul_comm]
  exact hz.face_tilt c

end Tail

end
end Tidal.Soliton
