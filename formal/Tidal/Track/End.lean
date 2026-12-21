import Tidal.Track.Ladder

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α : Type*} {s : Scale α} {δ G : ℝ} {A g f : α → ℝ} {k m : ℕ}
open Soliton Singular
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {R : Submodule ℝ X}
  {e : X} {p : Parameters α X} {i : Bool} {u : α → X → ℂ} {j : α}
variable {d : Data α X}

namespace Start
variable (q : Start s R e d A m δ G)
include q

theorem last : Aligned s R A d.g d.f0 m δ false (d.leg A m) := by
  have h := q.aligned le_rfl
  rwa [wall_even q.even] at h

theorem clearance : ∀ᶠ j in s.l,
    2 + δ ≤ ((d.start A m).g j 0).re ∧
    margin δ G * d.time A m j ≤ d.time A m j + ((d.start A m).f j 0).re ∧
    ((d.start A m).d j 0).re ≤ -margin δ G * d.time A m j := by
  have hb := buffer_pos q.timing.pos G
  filter_upwards [q.last.rate,q.timing.terminal (le_refl m),q.timing.inside (le_refl m),
    q.last.intercept _ hb,q.last.neg] with j hr hv hi he hd
  have ht := margin_mul q.timing.pos hi.stop
  have hp := mul_pos hb hi.positive
  refine ⟨hr.symm ▸ hv.1,?_,?_⟩
  · simp only [Data.start,Parameters.incoming,Complex.neg_re,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hr,Data.time]
    linarith [(abs_le.mp he).2,hi.inactive]
  · change ((d.leg A m).line false (j,date A d.g d.f0 m j) 0).re ≤
      -margin δ G * date A d.g d.f0 m j
    linarith [mul_le_mul_of_nonneg_right (buffer_le δ G) hi.positive.le]

theorem central : Central s R (d.start A m) (margin δ G) := by
  have ht : Datum s R (fun j _ => (d.time A m j:ℂ)) := .fixed (q.timing.size_date le_rfl)
  have hu : Datum s R (fun j x => Complex.exp (-(d.leg A m).l j x)) := by
    apply (q.last.n.inverse q.last.na).congr
    filter_upwards [(q.last.n.tame.apart q.last.na).ne] with z hz
    rw [Parameters.l,Complex.exp_neg,Complex.exp_log hz]
  refine ⟨q.timing.at_date le_rfl,q.timing.size_date le_rfl,q.last.r,
    (q.last.H.sub (q.last.r.mul ht)).neg,q.last.d.add (q.last.drift.mul ht),
    q.last.n.log q.last.na q.last.pos,q.last.o,hu,margin_pos q.timing.pos G,?_⟩
  filter_upwards [q.clearance] with j hj
  exact ⟨(add_le_add_right (margin_le q.timing.pos G) 2).trans hj.1,hj.2⟩

end Start

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {S : Submodule ℝ P} {d : Data α (ℂ × P)}

def shift (d : Data α (ℂ × P)) (A : α → ℝ) (m : ℕ) (j : α) (x : ℂ × P) :=
  (d.start A m).adjust.d j x - (d.start A m).d j x

theorem Start.shift_data (q : Start s (plane S) (Jets.axis P) d A m δ G) :
    Datum s (plane S) (shift d A m) :=
  q.central.adjust.d.sub q.central.d

omit [FiniteDimensional ℂ P] in
theorem shift_center (d : Data α (ℂ × P)) (A : α → ℝ) (m : ℕ) (j : α) (x : P) :
    shift d A m j (0,x) = 0 := by
  rw [shift,EndData.adjust_center,sub_self]

end
end Tidal.Track
