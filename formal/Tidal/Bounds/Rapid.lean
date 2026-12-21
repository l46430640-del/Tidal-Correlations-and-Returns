import Tidal.Bounds.Tiny

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {A : α → ℝ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : α → X → E}

/-- Holomorphic and exponentially small on a disk with an admissible radius. -/
structure Rapid (s : Scale α) (A : α → ℝ) (u : α → X → E) : Prop where
  diff : ∀ᶠ z in (s.space X).l, DifferentiableAt ℂ (u z.1) z.2
  size : Tiny (s.space X) (fun z => A z.1) (fun z => u z.1 z.2)

namespace Rapid

theorem tame (hf : Rapid s A f) (h : Late s A) :
    Tame s f := ⟨hf.diff,hf.size.bounded (h.space X)⟩

theorem central (hf : Rapid s A f) : Tiny s A (fun i => f i 0) :=
  hf.size.pull (s.center X)

theorem pull (hf : Rapid s A f) {p : β → α} (k : Over s t p) :
    Rapid t (fun i => A (p i)) (fun i => f (p i)) :=
  ⟨(k.space X).tends.eventually hf.diff,hf.size.pull (k.space X)⟩

theorem congr (hf : Rapid s A f)
    (h : ∀ᶠ z in (s.space X).l, f z.1 z.2 = g z.1 z.2) : Rapid s A g := by
  refine ⟨?_,hf.size.congr h⟩
  filter_upwards [hf.diff, Scale.uniform_near h] with z hd he
  exact (Filter.EventuallyEq.differentiableAt_iff he).mp hd

theorem add (hf : Rapid s A f) (hg : Rapid s A g) (h : Late s A) :
    Rapid s A (fun i x => f i x + g i x) :=
  ⟨(hf.diff.and hg.diff).mono fun _ k => k.1.add k.2,hf.size.add hg.size (h.space X)⟩

theorem neg (hf : Rapid s A f) : Rapid s A (fun i x => -f i x) :=
  ⟨hf.diff.mono fun _ k => k.neg,hf.size.neg⟩

theorem sub (hf : Rapid s A f) (hg : Rapid s A g) (h : Late s A) :
    Rapid s A (fun i x => f i x - g i x) :=
  ⟨(hf.diff.and hg.diff).mono fun _ k => k.1.sub k.2,hf.size.sub hg.size (h.space X)⟩

theorem gradient (hf : Rapid s A f) (h : Late s A) :
    Tiny (s.space X) (fun z => A z.1) (fun z => fderiv ℂ (f z.1) z.2) := by
  obtain ⟨c,hc,h'⟩ := hf.size
  obtain ⟨a,ha⟩ := Scale.uniform.mp (hf.diff.and h')
  have he : Tiny s A (fun i => Real.exp (-c*A i)) :=
    ⟨c,hc,.of_forall fun i => by simp [abs_of_pos (Real.exp_pos _)]⟩
  have hb : Bounded s (fun i => (s.size (a-1) i)⁻¹) := by
    exact ⟨-(a-1),.of_forall fun i => by
      rw [Scale.neg,Real.norm_of_nonneg (inv_nonneg.mpr (s.pos _ _).le)]⟩
  apply ((he.mul hb h).pull (s.fst X)).mono
  refine Scale.uniform.mpr ⟨a-1,?_⟩
  filter_upwards [ha,s.enlarge a 2] with i hi he' x hx
  have hr : ‖x‖ + s.size (a-1) i < s.size a i := by linarith
  change ‖fderiv ℂ (f i) x‖ ≤ ‖Real.exp (-c*A i) * (s.size (a-1) i)⁻¹‖
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (s.pos _ _).le)),
    ← div_eq_mul_inv]
  exact Disk.cauchy_ball (s.pos _ _) (Real.exp_pos _).le hr
    (fun _ hy => (hi _ (mem_ball_zero_iff.mp hy)).1)
    (fun _ hy => (hi _ (mem_ball_zero_iff.mp hy)).2)

theorem derivative [FiniteDimensional ℂ X] [CompleteSpace E]
    (hf : Rapid s A f) (h : Late s A) (v : X) :
    Rapid s A (fun i x => fderiv ℂ (f i) x v) :=
  ⟨((hf.tame h).derivative v).diff, (hf.gradient h).product (h.space X)
    (Bounded.const _ v) (.of_forall fun _ => ContinuousLinearMap.le_opNorm _ _)⟩

theorem iterate [FiniteDimensional ℂ X] {u : α → X → ℂ} (hu : Rapid s A u)
    (h : Late s A) (e : X) (n : ℕ) : Rapid s A (fun i => (Jets.D e)^[n] (u i)) := by
  induction n with
  | zero => exact hu
  | succ n ih => simp only [Function.iterate_succ_apply']; exact ih.derivative h _

end Rapid

end
end Tidal.Bounds
