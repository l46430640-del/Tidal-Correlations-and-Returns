import Tidal.Track.Data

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

omit [NormedSpace ℂ X] in
theorem translate_step (p : Parameters α X) (u v : α → X → ℂ) (i : Bool) :
    (translate p u).step i v = translate (p.step i v) u := by
  have he : (translate p u).ell = p.ell := rfl
  unfold Parameters.step
  rw [he]
  unfold translate
  simp only
  congr 1
  funext j x
  ring

namespace Start
variable (q : Start s R e d A m δ G)
include q

theorem initial : Aligned s R A d.g d.f0 0 δ (wall 0) (d.leg A 0) := by
  have ht : Datum s R (fun j _ => (A j:ℂ)) := .fixed q.timing.size
  have hb := (Datum.const (c := 1) rfl).sub ((q.w.power 2).scale (c := 4) (by simp))
  refine ⟨q.w,q.n,q.slopes 0 (Nat.zero_le _),(q.w.mul ht).sub q.f,
    q.twist.sub (hb.mul ht),q.pos,q.na,?_,?_,?_⟩
  · exact .of_forall fun _ => by simp [speed,Data.leg,Data.first,Data.g]
  · intro ε hε
    filter_upwards [q.timing.late.top.eventually (eventually_ge_atTop 0)] with j hj
    simp [Data.leg,Data.first,anchor,Data.g,Data.f0]
    exact mul_nonneg hε.le hj
  · filter_upwards [q.neg] with j hj
    rw [wall,date,d.initial_twist]
    exact hj

theorem aligned (hk : k ≤ m) :
    Aligned s R A d.g d.f0 k δ (wall k) (d.leg A k) := by
  induction k with
  | zero => exact q.initial
  | succ k ih =>
    have ha := ih (by omega)
    have hg := ha.good q.timing hk (by rw [d.active]; exact q.slopes _ hk)
      (by rw [d.active]; exact q.active _ hk)
    exact ha.step q.timing hk hg (d.slope (k+2))

theorem rule_at (hk : k < m) (u : α → X → ℂ) :
    Next s e (translate (d.leg A k) u) (d.slope (k+2)) := by
  have he (j : α) : (translate (d.leg A k) u).jump true j = d.coeff j k / d.slope (k+1) j := by
    funext x
    change (d.leg A k).coeff j x / (d.leg A k).j j x = _
    rw [d.height,d.active]
    rfl
  filter_upwards with z
  rw [q.rule k hk,he]
  change _ = (d.leg A k).o z.1 z.2 + _
  rw [d.other]
  rfl

theorem reflection (hk : k < m) (hu : Datum s R u) (hz : ∀ᶠ j in s.l, u j 0 = 0) :
    Reflection (q.timing.band hk) R (wall k) (translate (d.leg A k) u)
      (d.time A k) (d.time A (k+1)) (margin δ G) := by
  have hq := (q.aligned hk.le).adjust hu hz
  apply hq.reflection q.timing hk
  apply hq.good q.timing hk
  · change Datum s R (d.leg A k).j
    rw [d.active]
    exact q.slopes _ hk
  · change Away s (fun j => (d.leg A k).j j 0)
    rw [d.active]
    exact q.active _ hk

end Start

end
end Tidal.Track
