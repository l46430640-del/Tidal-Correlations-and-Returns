import Tidal.Disk.Weights
import Tidal.Disk.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

/-- A closed set of real times and an integrable envelope. The propagation
estimates work even for a disconnected set; only the PDE uses an interval. -/
structure Window extends Clock where
  times : Set ℝ
  closed : IsClosed times

namespace Window

variable (w : Window)

def radius (t : ℝ) := 1 - w.tail t

def future (t : ℝ) := w.times ∩ Ioi t

theorem measurable (t : ℝ) : MeasurableSet (w.future t) :=
  w.closed.measurableSet.inter measurableSet_Ioi

theorem mono : Monotone w.radius := fun _ _ h => sub_le_sub_left (w.antitone_tail h) _

theorem radius_le (t : ℝ) : w.radius t ≤ 1 := sub_le_self _ (w.tail_nonneg _)

theorem continuous_radius : Continuous w.radius := continuous_const.sub w.continuous_tail

variable {X : Type*} [NormedAddCommGroup X]

def disk (t : ℝ) : Set X := ball (0:X) (w.radius t)

def tube : Set (ℝ × X) := {p | p.2 ∈ w.disk p.1}

def region : Set (ℝ × X) := (w.times ×ˢ univ) ∩ w.tube

def d (t : ℝ) (x : X) := w.gap (1 - ‖x‖) t

def weight (t : ℝ) (x : X) := Real.sqrt (w.d t x)

theorem open_tube : IsOpen (w.tube (X := X)) :=
  isOpen_lt (continuous_snd.dist continuous_const) (w.continuous_radius.comp continuous_fst)

theorem continuous_d : Continuous (fun p : ℝ × X => w.d p.1 p.2) :=
  (continuous_const.sub continuous_snd.norm).sub (w.continuous_tail.comp continuous_fst)

theorem d_eq (t : ℝ) (x : X) : w.d t x = w.radius t - ‖x‖ := by
  unfold d radius Clock.gap
  ring

variable {w} {x : X} {s t : ℝ}

theorem inside : x ∈ w.disk t ↔ ‖x‖ < w.radius t := by simp [disk]

theorem pos : 0 < w.d t x ↔ x ∈ w.disk t := by rw [d_eq, sub_pos, inside]

theorem weight_pos (hx : x ∈ w.disk t) : 0 < w.weight t x := Real.sqrt_pos.mpr (pos.mpr hx)

theorem weight_le (w : Window) (t : ℝ) (x : X) : w.weight t x ≤ 1 :=
  (Real.sqrt_le_sqrt ((w.gap_le _ _).trans (sub_le_self 1 (norm_nonneg x)))).trans_eq
    Real.sqrt_one

theorem sq_weight (hx : x ∈ w.disk t) : w.weight t x ^ 2 = w.d t x :=
  Real.sq_sqrt (pos.mpr hx).le

theorem nested (h : t ≤ s) : (w.disk t : Set X) ⊆ w.disk s := ball_subset_ball (w.mono h)

theorem mono_d (x : X) (h : t ≤ s) : w.d t x ≤ w.d s x := w.mono_gap _ h

theorem mono_weight (x : X) (h : t ≤ s) : w.weight t x ≤ w.weight s x :=
  Real.sqrt_le_sqrt (mono_d _ h)

theorem belong (ht : t ∈ w.times) (hx : x ∈ w.disk t) : (t,x) ∈ w.region :=
  ⟨⟨ht,mem_univ _⟩,hx⟩

theorem half {y : X} (hy : y ∈ closedBall x (w.d t x / 2)) :
    w.d t x / 2 ≤ w.d t y := by
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [d_eq] at hy
  rw [d_eq, d_eq]
  linarith [norm_le_norm_sub_add y x]

theorem half_inside {y : X} (hx : x ∈ w.disk t) (hy : y ∈ closedBall x (w.d t x/2)) :
    y ∈ w.disk t :=
  pos.mp ((half_pos (pos.mpr hx)).trans_le (half hy))

theorem half_weight {y : X} (hx : x ∈ w.disk t) (hy : y ∈ closedBall x (w.d t x/2)) :
    w.weight t x ≤ 2 * w.weight t y := by
  have hp := weight_pos hx
  have hq := weight_pos (half_inside hx hy)
  nlinarith [sq_weight hx, sq_weight (half_inside hx hy), half hy]

theorem cost_eq (w : Window) (s : ℝ) (x : X) :
    w.cost (1-‖x‖) s = w.rate s / w.weight s x := rfl

theorem slopeCost_eq (w : Window) (s : ℝ) (x : X) :
    w.slopeCost (1-‖x‖) s = w.cost (1-‖x‖) s / w.d s x := rfl

end Window

end
end Tidal.Disk
