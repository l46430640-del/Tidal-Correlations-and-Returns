import Tidal.Universal.Mesh
import Mathlib.Topology.Baire.Lemmas

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

variable {f₀ : ℝ → ℝ} {K : Set ℝ} {ρ : ℝ} {n : ℕ}

/-- An arbitrarily sparse sequence of finite intervals. Each hit
persists on an open set, which can shrink as the intervals recede. -/
theorem windows {A : ℕ → ℝ → Prop} (hc : Icc 0 P ⊆ closure J)
    (ha : ∀ x ∈ J, ∀ᶠ j in atTop, ∀ᶠ y in 𝓝 x, A j y)
    {p : ℕ → Prop} (hu : ∃ᶠ n in atTop, p n) (l : ℕ → ℕ) :
    ∀ᶠ x in residual ℝ, x ∈ Icc 0 P →
      ∃ᶠ n in atTop, p n ∧ ∀ j ∈ Icc n (l n), A j x := by
  let H (k : ℕ) := {x | x ∈ Icc 0 P → ∃ n ≥ k, p n ∧ ∀ j ∈ Icc n (l n), A j x}
  have hi (k : ℕ) : J ⊆ interior (H k) := by
    intro x hx
    obtain ⟨b,hb⟩ := eventually_atTop.mp (ha x hx)
    obtain ⟨n,hk,hn⟩ := frequently_atTop.mp hu (max k b)
    have hh : ∀ᶠ y in 𝓝 x, ∀ j ∈ Icc n (l n), A j y :=
      (eventually_all_finite (finite_Icc ..)).mpr fun j hj => hb j ((max_le_iff.mp hk).2.trans hj.1)
    exact mem_interior_iff_mem_nhds.mpr (hh.mono fun _ hy _ => ⟨n,(max_le_iff.mp hk).1,hn,hy⟩)
  have hd (k) : Dense (interior (H k)) := by
    intro x
    by_cases hx : x ∈ Icc 0 P
    · exact closure_mono (hi k) (hc hx)
    have ht : (Icc 0 P)ᶜ ⊆ H k := fun _ hy he => (hy he).elim
    exact subset_closure (interior_maximal ht isClosed_Icc.isOpen_compl hx)
  have hh : ∀ᶠ x in residual ℝ, ∀ k, x ∈ interior (H k) :=
    eventually_countable_forall.mpr fun k => residual_of_dense_open isOpen_interior (hd k)
  filter_upwards [hh] with x hx he
  exact frequently_atTop.mpr fun k => (interior_subset (hx k)) he

end
end Tidal.Universal
