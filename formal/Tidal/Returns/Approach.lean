import Tidal.Returns.Horizon
import Tidal.FreeFall.Strip

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Paths
variable {γ : Route} {R : ℝ → ℝ} {J D : Set ℝ}

def Clear (r : Reference) (J : Set ℝ) :=
  ∀ x ∈ J, sin (r.angle x) ≠ 0

theorem extend (hj : IsCompact J) (ha : Clear r J) :
    ∃ D, IsCompact D ∧ Clear r D ∧ ∃ d > 0, ∀ x ∈ J, ∀ y : ℝ, |y-x| ≤ d → y ∈ D := by
  obtain ⟨d,hd,he⟩ := hj.exists_cthickening_subset_open
    (isOpen_ne_fun (continuous_sin.comp r.continuous) (continuous_const (y := 0)))
    (fun _ hx => ha _ hx)
  exact ⟨_,hj.cthickening,fun _ hx => he hx,d,hd,fun x hx y hy =>
    mem_cthickening_of_dist_le _ x _ _ hx (by rwa [Real.dist_eq])⟩

/-- The laws cover clocks with pauses as well as arbitrary acceleration. -/
structure Observations (s : Model) (γ : Route) (a : ℝ) : Prop where
  area : Records.Laws s (γ.label a) .curvature
  sampling : Records.Sampling s (γ.label a)
  upper : StrictMonoOn (γ.length s a) (Ici a) →
    ∀ τ > 0, ∀ u v : ℝ, 1 ≤ u → u ≤ v → ∀ B : Set ℝ, Ioo u v ⊆ B → B ⊆ Icc u v →
      AtMost (bin s (γ.label a) B) (Records.proper (γ.remaining s a) τ)
        (6*(log v-log u)/π^2)
  common : StrictMonoOn (γ.length s a) (Ici a) →
    ∀ τ > 0, ∀ u v : ℝ, 1 ≤ u → u < v → ∀ B : Set ℝ, Ioo u v ⊆ B → B ⊆ Icc u v →
      ∀ᶠ t₀ in atTop, ∀ L, Tendsto (fun t =>
        ((bin s (γ.label a) B ∩ Ico t₀ t).ncard:ℝ)/Records.proper (γ.remaining s a) τ t)
        atTop (𝓝 L) → ∃ ρ ∈ Icc (0:ℝ) 1, L = 6*(log v-log u)/π^2*ρ ∧ Rates s a γ ρ

theorem restrict (h : Represents r s.g) (J : Set ℝ) :
    Cylinder s r (r.clock r.o.a) J :=
  fun p hp _ => h.all (s := s) p hp (mem_univ _)

theorem observe (h : Represents r s.g) (hs : Generic.Survey r.o C)
    (hg : γ.Runs s a) (hj : IsCompact J) (ha : Clear r J) (hv : ∀ᶠ i in atTop, γ.x i ∈ J) :
    Observations s γ a := by
  have he := restrict h J
  obtain ⟨hl,hf⟩ := hg.record he hs hj ha hv
  exact ⟨hl,hf,fun hh _ ht _ _ hu hv' _ => hg.upper hh he hs hj ha hv ht hu hv',
    fun hh _ ht _ _ hu hv' _ => hg.single hh he hs hj ha hv ht hu hv'⟩

theorem remote (h : Represents r s.g) (hs : Generic.Survey r.o C)
    (hg : γ.Runs s a) (ht : Tendsto γ.x atTop (𝓝 z)) (ho : sin (r.angle z) ≠ 0) :
    Observations s γ a := by
  obtain ⟨D,hd,ha,d,hp,hv⟩ := extend (r := r) (isCompact_singleton (x := z))
    (by rintro _ rfl; exact ho)
  apply observe h hs hg hd ha
  filter_upwards [ht.eventually (ball_mem_nhds z hp)] with i hi
  exact hv z (mem_singleton _) _ (by rw [← Real.dist_eq]; exact (mem_ball.mp hi).le)

end
end Tidal.Returns
