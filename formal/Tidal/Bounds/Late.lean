import Tidal.Bounds.Derivative

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {A : α → ℝ} {ε : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : α → E}

/-- The common logarithmic loss is o(A). -/
structure Late (s : Scale α) (A : α → ℝ) : Prop where
  top : Tendsto A s.l atTop
  slow : ∀ ε > 0, ∀ᶠ i in s.l, s.log i ≤ ε * A i

namespace Late

theorem pull (h : Late s A) {p : β → α} (k : Over s t p) :
    Late t (fun i => A (p i)) := by
  refine ⟨h.top.comp k.tends, fun ε hε => ?_⟩
  filter_upwards [k.tends.eventually (h.slow ε hε)] with i hi
  rwa [k.log]

theorem space (h : Late s A) (X : Type*) [NormedAddCommGroup X] :
    Late (s.space X) (fun z => A z.1) := h.pull (s.fst X)

theorem power (h : Late s A) (a : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in s.l, a * s.log i ≤ ε * A i := by
  have ha : 0 < |a|+1 := by positivity
  filter_upwards [s.nonneg,h.slow (ε / (|a|+1)) (div_pos hε ha)] with i hi h'
  refine (mul_le_mul_of_nonneg_right ((le_abs_self a).trans
    (le_add_of_nonneg_right zero_le_one)) hi).trans ?_
  have h'' := mul_le_mul_of_nonneg_left h' ha.le
  rwa [← mul_assoc,mul_div_cancel₀ _ ha.ne'] at h''

theorem upper (h : Late s A) (a : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in s.l, s.size a i ≤ Real.exp (ε*A i) :=
  (h.power a hε).mono fun _ hi => Real.exp_le_exp.mpr hi

theorem lower (h : Late s A) (a : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in s.l, Real.exp (-ε*A i) ≤ s.size a i := by
  filter_upwards [h.power (-a) hε] with i hi
  apply Real.exp_le_exp.mpr
  linarith

end Late

theorem Bounded.subexp (hf : Bounded s f) (h : Late s A) (hε : 0 < ε) :
    ∀ᶠ i in s.l, ‖f i‖ ≤ Real.exp (ε*A i) := by
  obtain ⟨a,ha⟩ := hf
  exact (ha.and (h.upper a hε)).mono fun _ hi => hi.1.trans hi.2

theorem Away.subexp (hf : Away s f) (h : Late s A) (hε : 0 < ε) :
    ∀ᶠ i in s.l, Real.exp (-ε*A i) ≤ ‖f i‖ := by
  obtain ⟨a,ha⟩ := hf
  exact ((h.lower a hε).and ha).mono fun _ hi => hi.1.trans hi.2

theorem Tame.subexp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℂ E]
    {u : α → X → E} (hu : Tame s u) (h : Late s A) (hε : 0 < ε) :
    ∀ᶠ i in s.l, ∀ x, ‖x‖ ≤ Real.exp (-ε*A i) →
      DifferentiableAt ℂ (u i) x ∧ ‖u i x‖ ≤ Real.exp (ε*A i) := by
  obtain ⟨a,b,ha⟩ := Tame.uniform.mp hu
  filter_upwards [ha,h.lower (a-1) hε,h.upper b hε,s.enlarge a 2] with i hi hl hu he x hx
  have hp := s.pos (a-1) i
  have hr : ‖x‖ < s.size a i := by linarith
  exact ⟨(hi x hr).1,(hi x hr).2.trans hu⟩

end
end Tidal.Bounds
