import Tidal.Disk.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window

/-- Real time and holomorphic space and parameters. -/
structure Regular (w : Window) (u : ℝ → X → E) : Prop where
  joint : ContinuousOn (Function.uncurry u) w.region
  diff : ∀ t ∈ w.times, ∀ x ∈ w.disk t, DifferentiableAt ℂ (u t) x

variable {w : Window} {u v : ℝ → X → E} {t : ℝ} {x : X}

theorem Regular.zero : Regular w (fun _ _ => (0:E) : ℝ → X → E) :=
  ⟨continuousOn_const, fun _ _ _ _ => differentiableAt_const _⟩

theorem Regular.sub (hu : Regular w u) (hv : Regular w v) : Regular w (u - v) :=
  ⟨hu.joint.sub hv.joint, fun _ ht _ hx => (hu.diff _ ht _ hx).sub (hv.diff _ ht _ hx)⟩

theorem Regular.time (hu : Regular w u) (hx : x ∈ w.disk t) :
    ContinuousOn (fun s => u s x) (w.future t) :=
  hu.joint.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hs => belong hs.1 (nested (mem_Ioi.mp hs.2).le hx)

variable [FiniteDimensional ℂ X]

theorem Regular.gradient (hu : Regular w u) :
    ContinuousOn (fun p : ℝ × X => fderiv ℂ (u p.1) p.2) w.region :=
  continuous_fderiv w.closed w.open_tube hu.joint hu.diff

theorem Regular.gradient_time (hu : Regular w u) (hx : x ∈ w.disk t) :
    ContinuousOn (fun s => fderiv ℂ (u s) x) (w.future t) :=
  hu.gradient.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hs => belong hs.1 (nested (mem_Ioi.mp hs.2).le hx)

theorem Regular.direction [CompleteSpace E] (hu : Regular w u) (e : X) :
    Regular w (fun t x => fderiv ℂ (u t) x e) :=
  ⟨hu.gradient.clm_apply continuousOn_const, fun _ ht _ hx =>
    variation e isOpen_ball (hu.diff _ ht) hx⟩

omit [FiniteDimensional ℂ X] in
theorem Regular.limit [CompleteSpace E] {f : ℕ → ℝ → X → E} (hf : ∀ n, Regular w (f n))
    (ht : TendstoUniformlyOn (fun n => Function.uncurry (f n)) (Function.uncurry u)
      atTop w.region) : Regular w u := by
  refine ⟨ht.continuousOn (Frequently.of_forall fun n => (hf n).joint), ?_⟩
  intro t h x hx
  refine uniform_holo (F := fun n => f n t) isOpen_ball (fun n => (hf n).diff t h) ?_ hx
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn y hy
  exact hn _ (belong h hy)

/-- Bounds in the supremum norm and the square-root weighted gradient norm. -/
structure Estimate (w : Window) (u : ℝ → X → E) (M : ℝ) : Prop where
  val : ∀ t ∈ w.times, ∀ x ∈ w.disk t, ‖u t x‖ ≤ M
  grad : ∀ t ∈ w.times, ∀ x ∈ w.disk t, ‖fderiv ℂ (u t) x‖ ≤ M / w.weight t x

variable {M : ℝ}

omit [FiniteDimensional ℂ X] in
theorem Estimate.diff (h : Estimate w (u-v) M) (hu : Regular w u) (hv : Regular w v)
    (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    ‖fderiv ℂ (u t) x - fderiv ℂ (v t) x‖ ≤ M / w.weight t x := by
  rw [← fderiv_sub (hu.diff _ ht _ hx) (hv.diff _ ht _ hx)]
  exact h.grad t ht x hx

omit [FiniteDimensional ℂ X] in
theorem Estimate.zero (hM : 0 ≤ M) : Estimate w (fun _ _ => (0:E) : ℝ → X → E) M :=
  ⟨fun _ _ _ _ => by simpa, fun _ _ _ hx => by
    simpa using div_nonneg hM (weight_pos hx).le⟩

end
end Tidal.Disk
