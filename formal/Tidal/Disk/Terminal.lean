import Tidal.Disk.Interior

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {L : ℝ → X → ι → ℂ} {s t : ℝ} {x : X}

/-- Holomorphic coefficient, with the size condition stated separately. -/
structure Hol (S : Set ℝ) {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (C : ℝ → X → F → Y) : Prop where
  joint : ContinuousOn (fun p : ℝ × X × F => C p.1 p.2.1 p.2.2) (S ×ˢ ball 0 1)
  diff : ∀ t ∈ S, ∀ x : X × F, x ∈ ball 0 1 →
    DifferentiableAt ℂ (fun y : X × F => C t y.1 y.2) x

/-- The equation holds up to the two relative time endpoints. Spatial
parameters have the same analytic domain as the spatial coordinate. -/
structure Terminal (S : Set ℝ) (ε : ℝ → ℝ) (e : X) (L : ℝ → X → ι → ℂ)
    (A : ℝ → X → (ι → ℂ) → ι → ℂ)
    (B : ℝ → X → (ι → ℂ) → (ι → ℂ) →L[ℂ] (ι → ℂ))
    (u : ℝ → X → ι → ℂ) : Prop where
  joint : ContinuousOn (Function.uncurry u) (S ×ˢ ball 0 (1/2))
  diff : ∀ t ∈ S, ∀ x, ‖x‖ < 1/2 → DifferentiableAt ℂ (u t) x
  time : ∀ t ∈ S, ∀ x, ‖x‖ < 1/2 →
    HasDerivWithinAt (fun r => u r x) (L t x * u t x +
      (A t x (u t x) + B t x (u t x) (fderiv ℂ (u t) x e))) S t
  bound : ∀ t ∈ S, ∀ x, ‖x‖ < 1/2 → ‖u t x‖ ≤ 4 * remaining S ε t
  gradient : ∀ t ∈ S, ∀ x, ‖x‖ < 1/2 → ‖fderiv ℂ (u t) x‖ ≤ 64 * remaining S ε t
  reality : ∀ R, RealData S R e L A B → ∀ t ∈ S, ∀ x, ‖x‖ < 1/2 → x ∈ R → IsReal (u t x)
  endvalue : ∀ b, IsGreatest S b → ∀ x, ‖x‖ < 1/2 → u b x = 0
  decay : ∀ η > (0:ℝ), ∀ᶠ t in atTop, t ∈ S → ∀ x, ‖x‖ < 1/2 →
    ‖u t x‖ < η ∧ ‖fderiv ℂ (u t) x‖ < η

variable {ε : ℝ → ℝ} {e : X}
  {A : ℝ → X → (ι → ℂ) → ι → ℂ}
  {B : ℝ → X → (ι → ℂ) → (ι → ℂ) →L[ℂ] (ι → ℂ)}
  [FiniteDimensional ℂ X]

set_option maxHeartbeats 800000 in
theorem Evolution.terminal (I : Segment S) (b : Envelope S ε)
    (q : Evolution (b.window I) X (ι → ℂ)) (h : Diagonal S L)
    (hp : q.P = Diagonal.transport I L) :
    Terminal S ε q.e L q.A q.B q.solve := by
  let w := b.window I
  have hi {y : X} (hy : ‖y‖ < 1/2) (t : ℝ) : y ∈ w.disk t :=
    b.member I (hy.trans (by norm_num)) t
  refine ⟨q.small.1.joint.mono ?_, fun _ ht _ hx => q.small.1.diff _ ht _ (hi hx _),
    fun _ ht _ hx => q.derivative I h hp ht (hi hx _),
    fun _ ht _ hx => q.endpoint_estimate ht hx, fun _ ht _ hx => q.gradient_estimate ht hx,
    fun _ hr _ ht _ hx hR => q.real_solution I h hp hr ht (hi hx _) hR, ?_, ?_⟩
  · intro p hp
    exact Window.belong hp.1 (hi (mem_ball_zero_iff.mp hp.2) _)
  · intro t ht x hx
    have hm := q.endpoint_estimate ht.1 hx
    rw [remaining_zero ht,mul_zero] at hm
    exact norm_le_zero_iff.mp hm
  · intro η hη
    filter_upwards [(b.tends I).eventually (gt_mem_nhds
      (by positivity : (0:ℝ) < η/64))] with t ht hts x hx
    exact ⟨(q.endpoint_estimate hts hx).trans_lt (by linarith),
      (q.gradient_estimate hts hx).trans_lt (by linarith)⟩

theorem backward (I : Segment S) (b : Envelope S ε) (he : ‖e‖ ≤ 1)
    (h : Diagonal S L) (ha : Hol S A) (hb : Hol S B)
    (hA : ∀ t ∈ S, ∀ x, ‖x‖ < 1 → ∀ v, ‖v‖ < 1 → ‖A t x v‖ ≤ ε t)
    (hB : ∀ t ∈ S, ∀ x, ‖x‖ < 1 → ∀ v, ‖v‖ < 1 → ‖B t x v‖ ≤ ε t) :
    ∃ u, Terminal S ε e L A B u := by
  let w := b.window I
  let q : Evolution w X (ι → ℂ) :=
    ⟨e,Diagonal.transport I L,A,B,he,h.flow (w := w) I,
      ⟨ha.joint,ha.diff,fun _ ht x hx v hv => (hA _ ht x hx v hv).trans_eq (b.rate I ht).symm⟩,
      ⟨hb.joint,hb.diff,fun _ ht x hx v hv => (hB _ ht x hx v hv).trans_eq (b.rate I ht).symm⟩⟩
  exact ⟨q.solve,q.terminal I b h rfl⟩

end
end Tidal.Disk
