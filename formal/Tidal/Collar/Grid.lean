import Tidal.Collar.Germ

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Realize Takeoff Weighted
open scoped ContDiff ENat
variable {a r p d : Piece} {x y z A B w δ P : ℝ} {k : ℕ}
variable {ι : Type*} {u : ι → ℝ} {f : ι → Piece}

structure Grid (w : ℝ) (u : ι → ℝ) : Prop where
  pos : 0 < w
  gap : ∀ i j, i ≠ j → 2*w ≤ |u i-u j|

def inside (w : ℝ) (u : ι → ℝ) (x : ℝ) (i : ι) := |x-u i| < w

open scoped Classical in
def selected (w : ℝ) (u : ι → ℝ) (f : ι → Piece) (r : Piece) (x : ℝ) :=
  if h : ∃ i, inside w u x i then (f h.choose).move (-u h.choose) else r

def install (w : ℝ) (u : ι → ℝ) (f : ι → Piece) (r : Piece) : Piece :=
  ⟨fun j x => (selected w u f r x).p j x,
    fun x => (selected w u f r x).d x,fun x => (selected w u f r x).q x⟩

theorem chosen (w : ℝ) (u : ι → ℝ) (f : ι → Piece) (r : Piece) (x : ℝ) :
    (install w u f r).Same (selected w u f r x) x := ⟨fun _ => rfl,rfl,rfl⟩

theorem idle (f : ι → Piece) (r : Piece) (h : ¬ ∃ i, inside w u x i) :
    (install w u f r).Same r x := by
  have he := chosen w u f r x
  rwa [selected,dif_neg h] at he

namespace Grid
variable (h : Grid w u)
include h

theorem unique {i j : ι} (hi : inside w u x i) (hj : inside w u x j) : i = j := by
  by_contra hne
  have he := (h.gap i j hne).trans (abs_sub_le _ x _)
  rw [abs_sub_comm (u i)] at he
  unfold inside at *
  linarith

theorem apply {i : ι} (hi : inside w u x i) (f : ι → Piece) (r : Piece) :
    (install w u f r).Same ((f i).move (-u i)) x := by
  have he : ∃ j, inside w u x j := ⟨_,hi⟩
  have hh := chosen w u f r x
  rwa [selected,dif_pos he,h.unique he.choose_spec hi] at hh

theorem interior {i : ι} (hi : inside w u x i) (f : ι → Piece) (r : Piece) :
    (install w u f r).Germ ((f i).move (-u i)) x := by
  have hc : Continuous (fun y => |y-u i|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hi)] with y hy
  exact h.apply (i := i) hy f r

theorem nearby (x : ℝ) : {i | |x-u i| < 2*w}.Finite := by
  have left : {i | |x-u i| < 2*w ∧ u i ≤ x}.Subsingleton := by
    intro i hi j hj
    by_contra hne
    exact not_lt_of_ge (h.gap i j hne) (abs_lt.mpr (by
      obtain ⟨hl,hr⟩ := abs_lt.mp hi.1
      obtain ⟨hl',hr'⟩ := abs_lt.mp hj.1
      constructor <;> linarith [hi.2,hj.2]))
  have right : {i | |x-u i| < 2*w ∧ x ≤ u i}.Subsingleton := by
    intro i hi j hj
    by_contra hne
    exact not_lt_of_ge (h.gap i j hne) (abs_lt.mpr (by
      obtain ⟨hl,hr⟩ := abs_lt.mp hi.1
      obtain ⟨hl',hr'⟩ := abs_lt.mp hj.1
      constructor <;> linarith [hi.2,hj.2]))
  exact (left.finite.union right.finite).subset fun i hi =>
    (le_total (u i) x).imp (fun h => ⟨hi,h⟩) fun h => ⟨hi,h⟩

theorem exterior (hx : ¬ ∃ i, inside w u x i)
    (he : ∀ i, |x-u i| = w → ((f i).move (-u i)).Germ r x) :
    (install w u f r).Germ r x := by
  have hn : ∀ᶠ y in 𝓝 x, ∀ i ∈ {i | |x-u i| < 2*w},
      inside w u y i → ((f i).move (-u i)).Same r y := by
    refine (eventually_all_finite (h.nearby x)).mpr fun i _ => ?_
    rcases (le_of_not_gt (fun hi => hx ⟨i,hi⟩) : w ≤ |x-u i|).eq_or_lt with hi|hi
    · exact (he i hi.symm).mono fun _ hy _ => hy
    have hc : Continuous (fun y => |y-u i|) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hi)] with y hy hz
    exact False.elim (not_lt_of_ge (le_of_lt hy) hz)
  filter_upwards [hn,ball_mem_nhds x h.pos] with y hy hd
  by_cases hh : ∃ i, inside w u y i
  · obtain ⟨i,hi⟩ := hh
    refine (h.apply hi f r).trans (hy i ?_ hi)
    rw [mem_ball,Real.dist_eq,abs_sub_comm] at hd
    exact (abs_sub_le _ y _).trans_lt (by rw [two_mul]; exact add_lt_add hd hi)
  exact idle f r hh

end Grid

end
end Tidal.Collar
