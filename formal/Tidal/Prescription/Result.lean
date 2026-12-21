import Tidal.Prescription.Geometry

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
variable {b₀ : Marked.Base} {hg : Solution P g}

/-- With changing reference solutions we retain an error estimate even
when the sequence of targets has no limit. -/
def Tracks (Y : ℕ → World) (α : ℕ → ℝ → ℝ) (l : ℕ → ℝ) :=
  ∀ᶠ n in atTop, Fall (Y n) (α n) (finalSpeed (Y n) (α n)) ∧
    |finalSpeed (Y n) (α n)-l n| < tol n

theorem Tracks.limit (h : Tracks Y α₀ l) (ht : Tendsto l atTop (𝓝 q)) :
    Realized Y α₀ q := by
  have he : Tendsto (fun n => finalSpeed (Y n) (α₀ n)-l n) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simp only [sub_zero,Real.norm_eq_abs]
      exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
        (h.mono fun _ hh => hh.2.le) tol_zero)
  have hs : Tendsto (fun n => finalSpeed (Y n) (α₀ n)) atTop (𝓝 q) := by
    simpa [Pi.add_def] using he.add ht
  refine ⟨ge_of_tendsto hs (h.mono fun _ hh => hh.1.ordered.le),h.mono fun _ hh => hh.1,hs,?_⟩
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (kasner_continuous.continuousAt.tendsto.comp hs)).congr'
      (h.mono fun _ hh => (final_eq hh.1).2.symm)

def Guided (hX : ∀ i, Solution P (X i)) (hY : ∀ i, Solution P (Y i))
    (hp : 0 < P) (hΞ : 0 < Ξ) (A : ℝ) (f : ℝ → ℝ) :=
  ∀ b, Start P b → ∀ μ, ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
    Tracks Y (fun n => path (hY n) hp hΞ A μ (launch b μ p))
      (fun n => f (origin (hX n) hp hΞ A μ (launch b μ p)))

theorem Guided.constant (h : Guided hX hY hp hΞ A f) (he : ∀ x, f x = q) (hb : Start P b₀)
    (μ : Plane) :
    ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
      Realized Y (fun n => path (hY n) hp hΞ A μ (launch b₀ μ p)) q :=
  (h b₀ hb μ).mono fun _ hh hc => (hh hc).limit (by simp_rw [he]; exact tendsto_const_nhds)

/-- Theorem 2, arbitrary radial slice. One sequence, chosen independently of
the connection and the two momenta, works throughout. -/
theorem stop (hg : Radial o κ c θ P g) (ht : o.a ≤ s)
    (hf : AEMeasurable f volume) (hq : ∀ x, 1 ≤ f x) (hΞ : 0 < Ξ) :
    ∃ (X Y : ℕ → World) (E₀ : ℕ → Set ℝ), ∃ hX : ∀ n, Solution P (X n),
      ∃ H : Physical P (clock o κ s) Ξ g Y E₀,
      (∀ n, Regular P (clock o κ s) (X n)) ∧ Asymptotic (clock o κ s) X g ∧
        Targeted P Y E₀ f ∧
        Guided hX H.approximation.solutions (period_pos hg.freq) hΞ (clock o κ s) f := by
  obtain ⟨X,Y,F,h₁,H,h₂,h₃,h₄,h₅⟩ := ending hg ht hf hq hΞ
  exact ⟨X,Y,F,h₁,H.physical (period_pos hg.freq) hΞ hg.toSolution h₄,h₂,h₃,h₄,
    fun _ hb μ => relabel (h₅.stops hq μ) (Marked.measurable hb μ)⟩

/-- The original limiting labels can be used for every typical background. -/
theorem original (h : Regular P A g) (hg : Solution P g)
    (hf : AEMeasurable f volume) (hq : ∀ x, 1 ≤ f x) (hp : 0 < P) (hΞ : 0 < Ξ) :
    ∃ (Y : ℕ → World) (E₀ : ℕ → Set ℝ), ∃ H : Physical P A Ξ g Y E₀,
      Targeted P Y E₀ f ∧ ∀ b, Start P b → ∀ μ, ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
        Realized Y (fun n => path (H.approximation.solutions n) hp hΞ A μ (launch b μ p))
          (f (origin hg hp hΞ A μ (launch b μ p))) := by
  obtain ⟨Y,F,H,_,h₀,h₁⟩ := limits h hg (.of_one hf hq) hp hΞ
  have ht := h₀.assigned hq
  refine ⟨Y,F,H.physical hp hΞ hg ht,ht,fun b hb μ => ?_⟩
  filter_upwards [h₁ b hb μ] with p hh hc
  exact (hh hc).resolve_left (fun he => (one_pos.trans_le (hq _)).ne' he.1)

end
end Tidal.Prescription
