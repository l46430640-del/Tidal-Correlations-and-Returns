import Tidal.Disk.Coefficient

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

structure Evolution (w : Window) (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  e : X
  P : ℝ → ℝ → X → E →L[ℂ] E
  A : ℝ → X → E → E
  B : ℝ → X → E → E →L[ℂ] E
  direction : ‖e‖ ≤ 1
  flow : Propagator w P
  free : Coefficient w A
  linear : Coefficient w B

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window

namespace Evolution
variable {w : Window} (q : Evolution w X E)
  {u v : ℝ → X → E} {t s M : ℝ} {x : X}

/-- The right hand side of the quasilinear equation, after the diagonal
linear part has been moved to the left. -/
def rhs (u : ℝ → X → E) (s : ℝ) (x : X) :=
  q.A s x (u s x) + q.B s x (u s x) (fderiv ℂ (u s) x q.e)

def force (u : ℝ → X → E) (t s : ℝ) (x : X) := -(q.P t s x (q.rhs u s x))

def next (u : ℝ → X → E) := back w (q.force u)

def solve := solution q.next

theorem value_bound (hu : Small w u) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    ‖q.rhs u t x‖ ≤ 1/64 * w.cost (1-‖x‖) t := by
  have hp := w.nonneg t
  have hw := weight_pos hx
  have ha := q.free.size t ht x (unit hx) _ (hu.unit ht hx)
  have hb := q.linear.size t ht x (unit hx) _ (hu.unit ht hx)
  refine (norm_add_le _ _).trans ((add_le_add ha (d := w.rate t / 128 * (1/2 / w.weight t x * 1)) ?_).trans ?_)
  · exact ((q.B t x (u t x)).le_opNorm _).trans (mul_le_mul hb
      (((fderiv ℂ (u t) x).le_opNorm q.e).trans
        (mul_le_mul (hu.2.grad _ ht _ hx) q.direction (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity))
  · rw [cost_eq]
    field_simp
    nlinarith [weight_le w t x]

theorem norm_force (ht : t ∈ w.times) (hs : s ∈ w.future t) (hx : x ∈ w.disk s) (a : E) :
    ‖-(q.P t s x a)‖ ≤ ‖a‖ := by
  rw [norm_neg]
  refine ((q.P t s x).le_opNorm a).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg a)
    (q.flow.size t ht s hs.1 (mem_Ioi.mp hs.2).le x (unit_ball hx))

variable [FiniteDimensional ℂ X] [CompleteSpace E]

theorem regular_rhs (hu : Small w u) : Regular w (q.rhs u) := by
  have ha := q.free.compose hu
  have hb := q.linear.compose hu
  have hv := hu.1.direction q.e
  exact ⟨ha.joint.add (hb.joint.clm_apply hv.joint), fun _ ht _ hx =>
    (ha.diff _ ht _ hx).add ((hb.diff _ ht _ hx).clm_apply (hv.diff _ ht _ hx))⟩

theorem source (hu : Small w u) : Source w (q.force u) (1/64) := by
  have hr := q.regular_rhs hu
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro t ht
    have hp := q.flow.slice ht
    exact ⟨(hp.joint.clm_apply hr.joint).neg, fun _ hs _ hx =>
      ((hp.diff _ hs _ hx).clm_apply (hr.diff _ hs _ hx)).neg⟩
  · intro s hs
    exact ((q.flow.start hs).clm_apply (hr.joint.comp (continuousOn_const.prodMk
      continuousOn_snd) (fun _ hp => belong hs hp.2))).neg
  · intro t ht s hs x hx
    exact (q.norm_force ht hs hx _).trans (q.value_bound hu hs.1 hx)

end Evolution

end
end Tidal.Disk
