import Tidal.Strip.Test

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Disk
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {t r : ℝ} {e x : X} {R : Submodule ℝ X}
  {F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ} {L : ℝ → X → ι → ℂ}
  {ε : ℝ → ℝ} {u : ℝ → X → ι → ℂ}

def factor (ι : Type*) [Fintype ι] : ℝ := 2 * (Fintype.card ι + 1 : ℝ)

theorem factor_pos (ι : Type*) [Fintype ι] : 0 < factor ι := by unfold factor; positivity

omit [NormedSpace ℂ X] in
theorem pair_mem {Y : Type*} [NormedAddCommGroup Y] {y : Y}
    (hx : ‖x‖ < r) (hy : ‖y‖ < r) : (x,y) ∈ ball 0 r := by
  rw [mem_ball_zero_iff,Prod.norm_def]
  exact max_lt hx hy

/-- The quasilinear equation in the original coordinates, without
splitting the source into constant and linear parts. -/
structure Solution (S : Set ℝ) (r : ℝ) (R : Submodule ℝ X) (e : X)
    (L : ℝ → X → ι → ℂ) (F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ)
    (ε : ℝ → ℝ) (u : ℝ → X → ι → ℂ) : Prop where
  joint : ContinuousOn (Function.uncurry u) (S ×ˢ ball 0 r)
  diff : ∀ t ∈ S, ∀ x, ‖x‖ < r → DifferentiableAt ℂ (u t) x
  time : ∀ t ∈ S, ∀ x, ‖x‖ < r →
    HasDerivWithinAt (fun s => u s x) (L t x * u t x +
      F t (x,u t x) (fderiv ℂ (u t) x e)) S t
  size : ∀ t ∈ S, ∀ x, ‖x‖ < r → ‖u t x‖ ≤ 4 * remaining S ε t
  real : ∀ t ∈ S, ∀ x, ‖x‖ < r → x ∈ R → IsReal (u t x)
  last : ∀ b, IsGreatest S b → ∀ x, ‖x‖ < r → u b x = 0

variable [DecidableEq ι] [FiniteDimensional ℂ X]

theorem solve_unit (I : Segment S) (he : ‖e‖ ≤ 1) (hr : e ∈ R)
    (hd : Diagonal S L) (hl : ∀ t ∈ S, ∀ x ∈ ball 0 1, x ∈ R → IsReal (L t x))
    (h : Tests S R F ε) (hn : ∀ t ∈ S, 0 ≤ ε t)
    (b : Envelope S (fun t => factor ι * ε t)) :
    ∃ u, Solution S (1/2) R e L F (fun t => factor ι * ε t) u := by
  have hR : RealData S R e L (constantPart F) (derivativePart F) :=
    ⟨hr,hl,fun _ ht _ hx hxr _ hv hvr => h.real none _ ht _
      (pair_mem (mem_ball_zero_iff.mp hx) hv) ⟨hxr,hvr⟩,
      fun _ ht _ hx hxr _ hv hvr _ hw => h.linear_real ht
        (pair_mem (mem_ball_zero_iff.mp hx) hv) ⟨hxr,hvr⟩ hw⟩
  have hA : ∀ t ∈ S, ∀ x, ‖x‖ < 1 → ∀ v, ‖v‖ < 1 →
      ‖constantPart F t x v‖ ≤ factor ι * ε t := by
    intro t ht x hx v hv
    have hcard : 0 ≤ (Fintype.card ι : ℝ) := by positivity
    exact (h.size none t ht _ (pair_mem hx hv)).trans
      (le_mul_of_one_le_left (hn t ht) (by unfold factor; linarith))
  have hB : ∀ t ∈ S, ∀ x, ‖x‖ < 1 → ∀ v, ‖v‖ < 1 →
      ‖derivativePart F t x v‖ ≤ factor ι * ε t := by
    intro t ht x hx v hv
    have h₀ := hn t ht
    apply (matrix_bound _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₀)
      (h.bounds ht (pair_mem hx hv))).trans
    unfold factor
    linarith
  obtain ⟨u,hu⟩ := backward I b he hd (h.hol none) h.holB hA hB
  refine ⟨u,hu.joint,hu.diff,?_,hu.bound,hu.reality R hR,hu.endvalue⟩
  intro t ht x hx
  have hm := b.bound I t
  rw [b.tail] at hm
  have hv : ‖u t x‖ < 1 := by linarith [hu.bound t ht x hx]
  rw [(h.affine t ht _ (pair_mem (hx.trans (by norm_num)) hv)).evaluate]
  exact hu.time _ ht _ hx

end
end Tidal.Strip
