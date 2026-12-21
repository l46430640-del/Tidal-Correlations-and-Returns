import Tidal.Prescription.Almost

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

def finalSpeed (g : World) (a : ℝ → ℝ) :=
  limUnder atTop (deriv (height g a)) / 2
def finalIndex (g : World) (a : ℝ → ℝ) :=
  limUnder atTop (fun t => Endpoint.index (scan g a t))

theorem final_eq (h : Fall g v q) :
    finalSpeed g v = q ∧ finalIndex g v = (Ranks.Kasner q:ℂ) := by
  rw [finalSpeed,finalIndex,h.rate.limUnder_eq,h.scalar.limUnder_eq]
  constructor <;> ring

theorem kasner_continuous : Continuous Ranks.Kasner := by
  unfold Ranks.Kasner
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  have hp : 0 < 1+x*(1+x) := by nlinarith [sq_nonneg (x+1/2)]
  positivity

structure Realized (Y : ℕ → World) (α : ℕ → ℝ → ℝ) (q : ℝ) : Prop where
  target : 1 ≤ q
  stops : ∀ᶠ n in atTop, Fall (Y n) (α n) (finalSpeed (Y n) (α n))
  speeds : Tendsto (fun n => finalSpeed (Y n) (α n)) atTop (𝓝 q)
  indices : Tendsto (fun n => finalIndex (Y n) (α n)) atTop (𝓝 (Ranks.Kasner q:ℂ))

theorem stops (h : ∀ᶠ n in atTop, 1 ≤ l n ∧ Received (X n) (Y n) (α₀ n) (l n) (tol n)) :
    ∀ᶠ n in atTop, Fall (Y n) (α₀ n) (finalSpeed (Y n) (α₀ n)) ∧
      |finalSpeed (Y n) (α₀ n)-l n| < tol n := by
  filter_upwards [h] with n hn
  obtain ⟨_,q,hq,he⟩ := hn.2.resolve_left (fun hh => by linarith only [hh.1,hn.1])
  rw [(final_eq hq).1]
  exact ⟨hq,he⟩

theorem realized (h : ∀ᶠ n in atTop, Received (X n) (Y n) (α₀ n) q (tol n)) :
    (q = 0 ∧ ∀ᶠ n in atTop, Tail (X n) (Y n) (α₀ n)) ∨ Realized Y α₀ q := by
  by_cases hu : q = 0
  · exact .inl ⟨hu,h.mono fun _ hn =>
      (hn.resolve_right (fun he => by linarith only [hu,he.1])).2⟩
  have hp := (h.exists.choose_spec.resolve_left fun h => hu h.1).1
  have ht := stops (l := fun _ => q) (h.mono fun _ hh => ⟨hp,hh⟩)
  have hl := tends (ht.mono fun _ hh => hh.2)
  refine .inr ⟨hp,ht.mono fun _ hh => hh.1,hl,?_⟩
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (kasner_continuous.continuousAt.tendsto.comp hl)).congr'
      (ht.mono fun _ hh => (final_eq hh.1).2.symm)

/-- Exhaustion is needed only in the error estimate, once for both
Killing momenta. A single sequence works on the entire launch cylinder. -/
theorem passengers {U : ℕ → Plane → Prop}
    (h : ∀ n, ‖μ‖ ≤ size P n →
      volume {p ∈ Voyage.range P (size P n) | ¬U n p} ≤ ENNReal.ofReal (tol n)) :
    ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 → ∀ᶠ n in atTop, U n p := by
  let V (n : ℕ) := {p ∈ Voyage.range P (size P n) | ‖μ‖ ≤ size P n ∧ ¬U n p}
  have hv (n) : volume (V n) ≤ ENNReal.ofReal (tol n) := by
    by_cases hn : ‖μ‖ ≤ size P n
    · apply le_trans (measure_mono _) (h n hn)
      exact fun _ hx => ⟨hx.1,hx.2.2⟩
    simp [V,hn]
  filter_upwards [rare hv] with p hp hx
  filter_upwards [hp,late P ‖μ‖,late P |p 1|] with n hn h₀ h₁
  exact of_not_not fun he => hn ⟨⟨hx,h₁⟩,h₀,he⟩

end
end Tidal.Prescription
