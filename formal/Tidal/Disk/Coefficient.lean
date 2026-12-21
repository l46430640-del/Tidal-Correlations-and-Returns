import Tidal.Disk.Fixed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The norm on `X × E` is the maximum norm. For the matrix coefficient we
use its operator norm, so the same bounds work for any Banach target. -/
structure Coefficient (w : Window) (A : ℝ → X → E → B) : Prop where
  joint : ContinuousOn (fun p : ℝ × X × E => A p.1 p.2.1 p.2.2) (w.times ×ˢ ball 0 1)
  diff : ∀ t ∈ w.times, ∀ x : X × E, x ∈ ball 0 1 →
    DifferentiableAt ℂ (fun y : X × E => A t y.1 y.2) x
  size : ∀ t ∈ w.times, ∀ x, ‖x‖ < 1 → ∀ u, ‖u‖ < 1 → ‖A t x u‖ ≤ w.rate t / 128

structure Propagator (w : Window) (P : ℝ → ℝ → X → E →L[ℂ] E) : Prop where
  joint : ContinuousOn (fun p : ℝ × ℝ × X => P p.1 p.2.1 p.2.2)
    (w.times ×ˢ w.times ×ˢ ball 0 1)
  diff : ∀ t ∈ w.times, ∀ s ∈ w.times, ∀ x ∈ ball 0 1, DifferentiableAt ℂ (P t s) x
  size : ∀ t ∈ w.times, ∀ s ∈ w.times, t ≤ s → ∀ x ∈ ball 0 1, ‖P t s x‖ ≤ 1

variable {w : Window} {A : ℝ → X → E → B} {P : ℝ → ℝ → X → E →L[ℂ] E}
  {u : ℝ → X → E} {s t : ℝ} {x : X}

omit [NormedSpace ℂ X] in
theorem Window.unit (hx : x ∈ w.disk t) : ‖x‖ < 1 :=
  (inside.mp hx).trans_le (w.radius_le _)

omit [NormedSpace ℂ X] in
theorem Window.unit_ball (hx : x ∈ w.disk t) : x ∈ ball 0 1 := by
  rw [mem_ball, dist_zero_right]
  exact unit hx

omit [NormedSpace ℂ X] [NormedSpace ℂ E] in
theorem in_prod {v : E} (hx : ‖x‖ < 1) (hv : ‖v‖ < 1) : (x,v) ∈ ball 0 1 := by
  rwa [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, and_iff_right hx]

theorem Small.unit (hu : Small w u) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    ‖u t x‖ < 1 := (hu.2.val t ht x hx).trans_lt (by norm_num)

theorem Coefficient.compose (h : Coefficient w A) (hu : Small w u) :
    Regular w (fun t x => A t x (u t x)) := by
  constructor
  · refine h.joint.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk hu.1.joint)) ?_
    rintro ⟨t,x⟩ ⟨⟨ht,_⟩,hx⟩
    exact ⟨ht,in_prod (unit hx) (hu.unit ht hx)⟩
  · intro t ht x hx
    exact (h.diff t ht (x,u t x) (in_prod (unit hx) (hu.unit ht hx))).comp x
      (differentiableAt_id.prodMk (hu.1.diff t ht x hx))

theorem Coefficient.lip (h : Coefficient w A) (ht : t ∈ w.times) (hx : x ∈ w.disk t)
    {a b : E} (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2) :
    ‖A t x a - A t x b‖ ≤ 4 * (w.rate t / 128) * ‖a-b‖ := by
  have hp := w.nonneg t
  refine cauchy_lip (by positivity) ?_ ?_ ha hb
  · intro y hy
    rw [mem_ball, dist_zero_right] at hy
    exact (h.diff t ht (x,y) (in_prod (unit hx) hy)).comp y
      ((differentiableAt_const x).prodMk differentiableAt_id)
  · intro y hy
    rw [mem_ball, dist_zero_right] at hy
    exact h.size t ht x (unit hx) y hy

theorem Propagator.slice (h : Propagator w P) (ht : t ∈ w.times) :
    Regular w (P t) :=
  ⟨h.joint.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp =>
    ⟨ht,hp.1.1,unit_ball (show p.2 ∈ w.disk p.1 from hp.2)⟩),
    fun _ hs _ hx => h.diff t ht _ hs _ (unit_ball hx)⟩

theorem Propagator.start (h : Propagator w P) (hs : s ∈ w.times) :
    ContinuousOn (fun p : ℝ × X => P p.1 s p.2) (w.times ×ˢ w.disk s) :=
  h.joint.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
    (fun _ hp => ⟨hp.1,hs,unit_ball hp.2⟩)

end
end Tidal.Disk
