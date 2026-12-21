import Tidal.Track.Corridor

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α : Type*} {s : Scale α} {δ G : ℝ} {A g f : α → ℝ} {k m : ℕ}

def anchor (A g f : α → ℝ) (j : α) := g j * A j - f j

def speed (g : α → ℝ) (k : ℕ) (j : α) := g j - k

def date (A g f : α → ℝ) : ℕ → α → ℝ
  | 0 => A
  | k+1 => fun j => middle (anchor A g f j) (speed g k j)

/-- Matching times depend only on the central unperturbed f and w.
They are fixed before varying any jet parameter. -/
structure Timing (s : Scale α) (A g f : α → ℝ) (m : ℕ) (δ G : ℝ) : Prop where
  late : Late s A
  size : Bounds.Bounded s A
  pos : 0 < δ
  gaps : ∀ᶠ j in s.l, m + 2 + δ ≤ g j ∧ g j ≤ G ∧ δ*A j ≤ -f j ∧ δ*A j ≤ A j + f j

theorem speed_succ (g : α → ℝ) (k : ℕ) (j : α) :
    speed g (k+1) j = speed g k j - 1 := by
  simp only [speed,Nat.cast_succ]
  ring

namespace Timing
variable (h : Timing s A g f m δ G)
include h

theorem terminal (hk : k ≤ m) :
    ∀ᶠ j in s.l, 2 + δ ≤ speed g k j ∧ speed g k j ≤ G := by
  filter_upwards [h.gaps] with j hj
  unfold speed
  have ht : (k:ℝ) ≤ m := by exact_mod_cast hk
  constructor <;> linarith [hj.1,hj.2.1,Nat.cast_nonneg (α := ℝ) k]

theorem rate (hk : k < m) : ∀ᶠ j in s.l, 3 ≤ speed g k j ∧ speed g k j ≤ G := by
  filter_upwards [h.terminal (Nat.succ_le_of_lt hk),h.terminal hk.le] with j hj hr
  rw [speed_succ] at hj
  exact ⟨by linarith [h.pos,hj.1],hr.2⟩

theorem inside (hk : k ≤ m) :
    ∀ᶠ j in s.l, Inside δ G (A j) (anchor A g f j) (speed g k j) (date A g f k j) := by
  induction k with
  | zero =>
    filter_upwards [h.gaps,h.late.top.eventually (eventually_gt_atTop 0)] with j hj ha
    simp only [date,speed,Nat.cast_zero,sub_zero]
    exact initial ha (by linarith [h.pos,hj.1,Nat.cast_nonneg (α := ℝ) m])
      hj.2.1 hj.2.2.1 hj.2.2.2 h.pos
  | succ k ih =>
    filter_upwards [ih (by omega),h.rate hk] with j hj hr
    rw [speed_succ]
    exact (hj.next h.pos hr.1 hr.2).1

theorem order (hk : k < m) :
    ∀ᶠ j in s.l, date A g f k j ≤ date A g f (k+1) j := by
  filter_upwards [h.inside hk.le,h.rate hk] with j hj hr
  exact (hj.next h.pos hr.1 hr.2).2

theorem at_date (hk : k ≤ m) : Late s (date A g f k) := by
  have ha := (h.inside hk).mono fun _ hi => hi.start
  exact ⟨tendsto_atTop_mono' _ ha h.late.top,fun ε hε =>
    ((h.late.slow ε hε).and ha).mono fun _ h' =>
      h'.1.trans (mul_le_mul_of_nonneg_left h'.2 hε.le)⟩

theorem size_date (hk : k ≤ m) : Bounds.Bounded s (date A g f k) := by
  apply ((Bounds.Bounded.const s (cap G)).mul h.size).mono
  filter_upwards [h.inside hk] with j hj
  rw [Real.norm_of_nonneg (hj.positive.le.trans hj.start),
    Real.norm_of_nonneg (mul_pos (cap_pos G) hj.positive).le]
  exact hj.stop

def band (h : Timing s A g f m δ G) (hk : k < m) :=
  Band.finite (h.at_date hk.le) (h.order hk)

theorem window (hk : k < m) : Window (h.band hk) (date A g f (k+1)) := by
  refine ⟨(h.order hk).mono fun _ hj => isGreatest_Icc hj,h.size_date hk,
    cap G,cap_pos G,during.mpr ?_⟩
  filter_upwards [h.inside hk,h.inside hk.le] with j hj ha t ht
  exact hj.stop.trans (mul_le_mul_of_nonneg_left (ha.start.trans ht.1) (cap_pos G).le)

end Timing

end
end Tidal.Track
