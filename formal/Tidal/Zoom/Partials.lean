import Tidal.Zoom.Stability

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

/-! A solution of two autonomous systems in the two coordinate
directions. Every iterated partial of a smooth observable is
again a smooth function of the state. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure System (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  time : E → E
  space : E → E
  temporal : ContDiff ℝ ∞ time
  spatial : ContDiff ℝ ∞ space

structure Solves (L : System E) (I : Set ℝ) (x : ℝ → ℝ → E) : Prop where
  domain : IsOpen I
  time : ∀ t ∈ I, ∀ r, HasDerivAt (fun u => x u r) (L.time (x t r)) t
  space : ∀ t ∈ I, ∀ r, HasDerivAt (x t) (L.space (x t r)) r

inductive Dir where
  | time
  | space

def partials : List Dir → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | [],f => f
  | .time :: p,f => fun t r => deriv (fun v => partials p f v r) t
  | .space :: p,f => fun t r => deriv (partials p f t) r

def read (f : E → ℝ) (x : ℝ → ℝ → E) (t r : ℝ) := f (x t r)

theorem expression (L : System E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p : List Dir) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ {I : Set ℝ} {x : ℝ → ℝ → E}, Solves L I x → ∀ t ∈ I, ∀ r,
        partials p (read f x) t r = g (x t r) := by
  induction p with
  | nil => exact ⟨f,hf,by intros; rfl⟩
  | cons d p ih =>
    obtain ⟨g,hg,h⟩ := ih
    have hd := hg.differentiable (by simp)
    have hm : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    cases d with
    | time =>
      refine ⟨_,hm.clm_apply L.temporal,?_⟩
      intro I x hx t ht r
      have he : (fun y => partials p (read f x) y r) =ᶠ[𝓝 t] g ∘ (fun u => x u r) :=
        by filter_upwards [hx.domain.mem_nhds ht] with y hy using h hx y hy r
      simp only [partials,he.deriv_eq]
      exact ((hd _).hasFDerivAt.comp_hasDerivAt t (hx.time t ht r)).deriv
    | space =>
      refine ⟨_,hm.clm_apply L.spatial,?_⟩
      intro I x hx t ht r
      have he : partials p (read f x) t = g ∘ x t := funext (h hx t ht)
      simp only [partials,he]
      exact ((hd _).hasFDerivAt.comp_hasDerivAt r (hx.space t ht r)).deriv

theorem derivatives {L : System E} {I : Set ℝ} {x : ℝ → ℝ → E} (h : Solves L I x)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p : List Dir) {t : ℝ} (ht : t ∈ I) (r : ℝ) :
    let F := read f x
    HasDerivAt (fun y => partials p F y r) (partials (.time :: p) F t r) t ∧
    HasDerivAt (partials p F t) (partials (.space :: p) F t r) r := by
  obtain ⟨g,hg,he⟩ := expression L hf p
  have hd := (hg.differentiable (by simp)) (x t r)
  refine ⟨DifferentiableAt.hasDerivAt ?_,DifferentiableAt.hasDerivAt ?_⟩
  · apply ((hd.hasFDerivAt.comp_hasDerivAt t (h.time t ht r)).differentiableAt).congr_of_eventuallyEq
    filter_upwards [h.domain.mem_nhds ht] with u hu
    exact he h u hu r
  have ha : partials p (read f x) t = g ∘ x t := funext (he h t ht)
  rw [ha]
  exact (hd.hasFDerivAt.comp_hasDerivAt r (h.space t ht r)).differentiableAt

end
end Tidal.Zoom
