import Tidal.Volterra.Bridge
import Tidal.Volterra.Inverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : Trajectory P} {X : Trajectory E}
  {U : Set (P × E)} {f : P × E → E}


variable {z : E} {a : ℝ → P} {x y : ℝ → E} {r σ : ℝ → ℝ} {t : ℝ}

variable [CompleteSpace E] {Λ : E →L[ℝ] E →L[ℝ] ℝ} {H : P × E → ℝ}
  {Φ : E → ℝ → E} {A : E → ℝ → ℝ} {M : E → E} {B : E → ℝ} {d : P}

/-- Local smooth dependence of the *entire* orbit and its action in the
uniform norm, with both endpoints included. -/
def Through (σ : ℝ → ℝ) (Φ : E → ℝ → E) (A : E → ℝ → ℝ)
    (M : E → E) (B : E → ℝ) (z : E) :=
  ∃ S : E → Trajectory E, ∃ D : E → Trajectory ℝ,
    ContDiffAt ℝ ∞ S z ∧ ContDiffAt ℝ ∞ D z ∧ ∀ᶠ y in 𝓝 z,
      EqOn (extend (S y) ∘ σ) (Φ y) (Ici 0) ∧
      EqOn (extend (D y) ∘ σ) (A y) (Ici 0) ∧ S y 1 = M y ∧ D y 1 = B y

structure Evolution (Λ : E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ → P) (r : ℝ → ℝ)
    (U : Set (P × E)) (H : P × E → ℝ) (f : P × E → E) (Φ : E → ℝ → E)
    (A : E → ℝ → ℝ) : Prop where
  generated : Generates Λ U H f
  coefficients : ContinuousOn a (Ici 0)
  orbits : ∀ y, Runs a r U f y (Φ y)
  starts : ∀ y, A y 0 = 0
  continuous : ∀ y, ContinuousOn (A y) (Ici 0)
  derivative : ∀ y t, 0 ≤ t →
    HasDerivWithinAt (A y) (r t • action Λ H f (a t,Φ y t)) (Ici t) t

namespace Evolution
variable (j : Evolution Λ a r U H f Φ A) (h : Clock σ r)
include j h

theorem identify (hp : EqOn (extend p ∘ σ) a (Ici 0)) (s : Solves p U f z X) :
    EqOn (extend X ∘ σ) (Φ z) (Ici 0) ∧
    EqOn (extend (integral (transform p (action Λ H f) X)) ∘ σ) (A z) (Ici 0) := by
  have g := j.generated
  have he := (s.run h g.field.continuousOn hp).unique (j.orbits z) j.coefficients
    h.continuous g.regular g.field
  refine ⟨he,?_⟩
  let Y := transform p (action Λ H f) X
  have hd (u) (hu : 0 ≤ u) :
      HasDerivWithinAt (A z) (r u • extend Y (σ u)) (Ici u) u := by
    have ha : extend Y (σ u) = action Λ H f ((extend p ∘ σ) u,(extend X ∘ σ) u) :=
      transform_apply g.cost_smooth.continuousOn s.1 (projIcc _ _ zero_le_one _)
    rw [ha,hp hu,he hu]
    exact j.derivative z u hu
  intro u hu
  exact ((h.integrate (j.starts z) (j.continuous z) hd hu).trans (zero_add _)).symm

theorem terminal (hd : Tendsto a atTop (𝓝 d)) (hm : ∀ y, Tendsto (Φ y) atTop (𝓝 (M y)))
    (hb : ∀ y, Tendsto (A y) atTop (𝓝 (B y))) (hz : (d,M z) ∈ U) :
    Through σ Φ A M B z ∧ Exact Λ M B z := by
  obtain ⟨p,he,hh⟩ := h.compactify j.coefficients hd
  have hp : EqOn (extend p ∘ σ) a (Ici 0) := fun t ht => hh t ht
  have g := j.generated
  obtain ⟨X,hX,_⟩ := (j.orbits z).finish h g.field.continuousOn hp (hm z) (he.symm ▸ hz)
  obtain ⟨S,_,s⟩ := family g.regular g.field hX
  let D := accumulated p (action Λ H f) S
  have hn : ∀ᶠ y in 𝓝 z, EqOn (extend (S y) ∘ σ) (Φ y) (Ici 0) ∧
      EqOn (extend (D y) ∘ σ) (A y) (Ici 0) ∧ S y 1 = M y ∧ D y 1 = B y := by
    filter_upwards [s.nearby] with y hy
    obtain ⟨e,k⟩ := j.identify h hp hy
    exact ⟨e,k,tendsto_nhds_unique_of_eventuallyEq (h.tendsto (S y)) (hm y)
      ((eventually_ge_atTop 0).mono fun _ ht => e ht),
      tendsto_nhds_unique_of_eventuallyEq (h.tendsto (D y)) (hb y)
        ((eventually_ge_atTop 0).mono fun _ ht => k ht)⟩
  exact ⟨⟨S,D,s.smooth,(s.accumulate g.regular g.cost_smooth).1,hn⟩,
    (s.exact_flow g 1).congr (hn.mono fun _ hy => hy.2.2.1.symm)
      (hn.mono fun _ hy => hy.2.2.2.symm)⟩

end Evolution

end
end Tidal.Volterra
