import Tidal.Prescription.Dense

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

def tag (S : Set ℝ) (f : ℝ → ℝ) := Sᶜ.indicator f

theorem tag_profile (hs : NullMeasurableSet S volume) (hf : AEMeasurable f volume)
    (hq : ∀ x, 1 ≤ f x) : Profile (tag S f) := by
  classical
  refine ⟨hf.indicator₀ hs.compl,fun x => ?_⟩
  by_cases hx : x ∈ S <;> simp [tag,Set.indicator,hx,hq]

theorem Profile.of_one (hf : AEMeasurable f volume) (hq : ∀ x, 1 ≤ f x) :
    Profile f := ⟨hf,fun x => .inr (hq x)⟩

def Targeted (P : ℝ) (Y : ℕ → World) (E₀ : ℕ → Set ℝ) (f : ℝ → ℝ) :=
  ∀ᵐ x ∂volume, x ∈ Ico 0 P → (∀ᶠ n in atTop, x ∈ E₀ n) ∧
    Tendsto (fun n => parameter (Y n) x) atTop (𝓝 (f x))

theorem Correct.assigned (h : Correct P X Y E₀ f) (hf : ∀ x, 1 ≤ f x) :
    Targeted P Y E₀ f :=
  h.mono fun x hx hc => ((hx hc).resolve_left fun h₀ => by linarith [h₀.1,hf x]).2

theorem ending (hg : Radial o κ c θ P g) (ht : o.a ≤ s)
    (hf : AEMeasurable f volume) (hq : ∀ x, 1 ≤ f x) (hΞ : 0 < Ξ) :
    ∃ (X Y : ℕ → World) (E₀ : ℕ → Set ℝ), ∃ hX : ∀ n, Solution P (X n),
      ∃ H : Approximation P (clock o κ s) g Y E₀,
      (∀ n, Regular P (clock o κ s) (X n)) ∧ Asymptotic (clock o κ s) X g ∧
        Targeted P Y E₀ f ∧ Moving hX H.solutions (period_pos hg.freq) hΞ (clock o κ s) f := by
  obtain ⟨X,hh,hs⟩ := approximate hg ht
  obtain ⟨Y,F,hX,H,h₀,h₁,_⟩ := diagonal_sequence hg.toSolution hh hs
    (Profile.of_one hf hq) (period_pos hg.freq) hΞ
  exact ⟨X,Y,F,hX,H,hh,hs,h₀.assigned hq,h₁⟩

/-- The choice of initial connection acts by vertical translation.
No condition on the size of the translation is necessary. -/
theorem relabel {V : Plane → Prop} (h : ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 → V p)
    (hv : Measurable v) :
    ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 → V (translate v p) := by
  filter_upwards [(translation hv).quasiMeasurePreserving.ae h] with p hh hc
  exact hh hc

theorem Moving.shift (h : Moving hX hY hp hΞ A f) (μ : Plane) (hv : Measurable v) :
    ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
      ∀ᶠ n in atTop, Received (X n) (Y n) (path (hY n) hp hΞ A μ (translate v p))
        (f (origin (hX n) hp hΞ A μ (translate v p))) (tol n) :=
  relabel (h μ) hv

theorem Assigned.shift (hg : Solution P g) (h : Assigned hg hY hp hΞ A f)
    (μ : Plane) (hv : Measurable v) :
    ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
      let q := f (origin hg hp hΞ A μ (translate v p))
      let α := fun n => path (hY n) hp hΞ A μ (translate v p)
      (q = 0 ∧ ∀ᶠ n in atTop, Tail g (Y n) (α n)) ∨ Realized Y α q :=
  relabel (h μ) hv

end
end Tidal.Prescription
