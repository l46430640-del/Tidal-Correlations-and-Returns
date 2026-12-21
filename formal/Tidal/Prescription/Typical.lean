import Tidal.Prescription.Sequence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Mosaic
open scoped ENNReal
variable {P x y z κ θ ε w r d : ℝ} {f : ℝ → ℝ} {S U K J : Set ℝ} {e : ℝ≥0∞}
  {N : ℕ} {i j : Fin N}
variable {u : Option (Set ℝ)} {q : ℝ} {a b : Fin N → ℝ} {Z : Fin N → Option (Set ℝ)}
open Quadrature Reduced Pilot Island Landing
variable {g G : World} {W : Fin N → World} {D : Fin N → Set ℝ} {T : Fin N → ℝ}
  {o : Turn.Orbit} {s c δ B M A : ℝ} {R : ℝ → ℝ} {m : Charge} {p : Plane}
  {α : Plane → Plane} {β : ℝ → Plane} {n : ℤ} {L : Set Plane}
open Regularity
variable {μ : Plane} {Ξ E Λ C : ℝ} {F : Set ℝ} {k : ℕ}
variable {v : ℝ → ℝ} {l : ℕ → ℝ} {X Y : ℕ → World}
  {α₀ : ℕ → ℝ → ℝ} {E₀ : ℕ → Set ℝ}
variable {hp : 0 < P} {hΞ : 0 < Ξ} {hX : ∀ n, Solution P (X n)} {hY : ∀ n, Solution P (Y n)}

def Moving (hX : ∀ n, Solution P (X n)) (hY : ∀ n, Solution P (Y n))
    (hp : 0 < P) (hΞ : 0 < Ξ) (A : ℝ) (f : ℝ → ℝ) :=
  ∀ μ, ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
    ∀ᶠ n in atTop, Received (X n) (Y n) (path (hY n) hp hΞ A μ p)
      (f (origin (hX n) hp hΞ A μ p)) (tol n)

def Assigned (hg : Solution P g) (hY : ∀ n, Solution P (Y n)) (hp : 0 < P)
    (hΞ : 0 < Ξ) (A : ℝ) (f : ℝ → ℝ) :=
  ∀ μ, ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
    let q := f (origin hg hp hΞ A μ p)
    let α := fun n => path (hY n) hp hΞ A μ p
    (q = 0 ∧ ∀ᶠ n in atTop, Tail g (Y n) (α n)) ∨ Realized Y α q

/-- At the j-th step both the locations and the radial reference
may change. No uniform bound on the reference sequence is assumed. -/
theorem diagonal_sequence (hg : Solution P g) (h : ∀ n, Regular P A (X n))
    (h' : Asymptotic A X g) (hf : Profile f) (hp : 0 < P) (hΞ : 0 < Ξ) :
    ∃ (Y : ℕ → World) (E₀ : ℕ → Set ℝ), ∃ hX : ∀ n, Solution P (X n),
      ∃ H : Approximation P A g Y E₀, Correct P X Y E₀ f ∧
        Moving hX H.solutions hp hΞ A f ∧
        ∀ n, volume {x ∈ Ico (0:ℝ) P | ¬Successful (X n) (Y n) (E₀ n) x (f x) (tol n)} ≤
          ENNReal.ofReal (tol n) := by
  obtain ⟨Y,F,hx,hy,hh⟩ := sequence h hf hp hΞ
  have h₀ : Approximation P A g Y F :=
    ⟨hy,diagonal hg hx hy h' (fun n => (hh n).accuracy),fun n => (hh n).arcs,
      fun n => (hh n).inside,fun n => (hh n).physics⟩
  exact ⟨Y,F,hx,h₀,normals (fun n => (hh n).normals),
    fun μ => passengers (fun n hμ => (hh n).flights μ hμ),fun n => (hh n).normals⟩

theorem typical (hg : Solution P g) (h : Regular P A g) (hf : Profile f)
    (hp : 0 < P) (hΞ : 0 < Ξ) :
    ∃ (Y : ℕ → World) (E₀ : ℕ → Set ℝ), ∃ H : Approximation P A g Y E₀,
      Correct P (fun _ => g) Y E₀ f ∧ Assigned hg H.solutions hp hΞ A f ∧
        ∀ n, volume {x ∈ Ico (0:ℝ) P | ¬Successful g (Y n) (E₀ n) x (f x) (tol n)} ≤
          ENNReal.ofReal (tol n) := by
  obtain ⟨Y,F,hx,H,h₀,h₁,hh⟩ := diagonal_sequence hg (fun _ => h) (reflexive g A) hf hp hΞ
  refine ⟨Y,F,H,h₀,fun μ => ?_,hh⟩
  filter_upwards [h₁ μ] with p h' hc
  exact realized (X := fun _ => g) (h' hc)

theorem Moving.stops (h : Moving hX hY hp hΞ A f) (hf : ∀ x, 1 ≤ f x)
    (μ : Plane) :
    ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
      ∀ᶠ n in atTop, let a := path (hY n) hp hΞ A μ p
        Fall (Y n) a (finalSpeed (Y n) a) ∧
          |finalSpeed (Y n) a-f (origin (hX n) hp hΞ A μ p)| < tol n := by
  filter_upwards [h μ] with p h' hc
  exact Prescription.stops ((h' hc).mono fun _ hh => ⟨hf _,hh⟩)

theorem Moving.constant (h : Moving hX hY hp hΞ A f) (hf : ∀ x, f x = q) (hq : 1 ≤ q)
    (μ : Plane) :
    ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
      Realized Y (fun n => path (hY n) hp hΞ A μ p) q := by
  filter_upwards [h μ] with p h' hc
  exact (realized ((h' hc).mono fun n hh => by rwa [hf] at hh)).resolve_left
    (fun hu => by linarith only [hu.1,hq])

end
end Tidal.Prescription
