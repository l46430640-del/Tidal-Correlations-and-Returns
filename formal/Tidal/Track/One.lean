import Tidal.Track.Schedule
import Tidal.Soliton.Reflection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α : Type*} {s : Scale α} {δ G : ℝ} {A g f : α → ℝ} {k m : ℕ}
open Soliton Singular
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {R : Submodule ℝ X}
  {e : X} {p : Parameters α X} {i : Bool} {u : α → X → ℂ} {j : α}

omit [NormedSpace ℂ X] in
theorem decreasing (i : Bool) (hr : 2 ≤ (p.r j 0).re) (hi : (p.r j 0).im = 0)
    {a t : ℝ} (ht : a ≤ t) : (p.line i (j,t) 0).re ≤ (p.line i (j,a) 0).re := by
  have hd : (p.drift i j 0).re ≤ 0 := by
    cases i <;> simp [Parameters.drift,Leg.flag,pow_two,hi] <;> nlinarith
  simp only [Parameters.line,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_left ht hd)

structure One (δ G : ℝ) (A g f : α → ℝ) (k : ℕ) (p : Parameters α X) (j : α) : Prop where
  corridor : Corridor δ G (A j) (anchor A g f j) (speed g k j)
    (date A g f k j) (date A g f (k+1) j) (p.H j 0).re (p.ell j 0).re
  speed_eq : (p.r j 0).re = speed g k j
  real : (p.r j 0).im = 0

namespace One
variable (h : One δ G A g f k p j)
include h
omit [NormedSpace ℂ X]

theorem before : margin δ G * date A g f k j ≤
    (face false (p.phase (j,date A g f k j) 0)).re := by
  simpa [face,Parameters.phase,Parameters.incoming,h.speed_eq] using h.corridor.before

theorem after : margin δ G * date A g f (k+1) j ≤
    (face true (p.phase (j,date A g f (k+1) j) 0)).re := by
  simpa [face,Parameters.phase,Parameters.incoming,h.speed_eq] using h.corridor.after

theorem inactive {t : ℝ} (ht : t ∈ Icc (date A g f k j) (date A g f (k+1) j)) :
    (p.incoming (j,t) 0).re ≤ t - margin δ G*t ∧
    (p.outgoing (j,t) 0).re ≤ t - margin δ G*t := by
  simpa [Parameters.incoming,Parameters.outgoing,Parameters.phase,h.speed_eq] using
    h.corridor.inactive ht

theorem nonpositive : (p.phase (j,date A g f k j) 0).re ≤ 0 := by
  have hm := h.before
  rw [face,if_neg (by decide : ¬ false = true),Complex.neg_re] at hm
  have ha := h.corridor.left.positive.trans_le h.corridor.left.start
  linarith [mul_pos (margin_pos h.corridor.pos G) ha]

theorem bound (i : Bool) {t : ℝ} (ht : date A g f k j ≤ t) :
    (p.line i (j,t) 0).re ≤ (p.line i (j,date A g f k j) 0).re ∧
    (p.after i (j,t) 0).re ≤ (p.line i (j,date A g f k j) 0).re := by
  have hr : 3 ≤ (p.r j 0).re := h.speed_eq.symm ▸ h.corridor.rate
  have hr' : 2 ≤ ((p.step i p.j).r j 0).re := by simp [Parameters.step]; linarith
  have hi : ((p.step i p.j).r j 0).im = 0 := by simp [Parameters.step,h.real]
  refine ⟨decreasing i (by linarith) h.real ht,?_⟩
  rw [← p.next_twist i p.j]
  refine (decreasing (!i) hr' hi ht).trans ?_
  rw [p.next_twist]
  cases i <;> simp [Parameters.after,Leg.flag,h.nonpositive]

theorem next_d (hd : (p.line i (j,date A g f k j) 0).re ≤ -δ*A j)
    (ht : date A g f k j ≤ date A g f (k+1) j) (u : α → X → ℂ) :
    ((p.step i u).line (!i) (j,date A g f (k+1) j) 0).re ≤ -δ*A j := by
  rw [p.next_twist]
  exact (h.bound i ht).2.trans hd

end One

end
end Tidal.Track
