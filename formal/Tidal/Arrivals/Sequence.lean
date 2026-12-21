import Tidal.Arrivals.Homogeneous

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Arrivals
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

def error (δ : ℕ → ℝ) (n : ℕ) := min (δ n) (Prescription.tol n)
def size (P : ℝ) (M : ℕ → ℝ) (n : ℕ) := max (M n) (Prescription.size P n)

def Fits (s : Model) {X Y : ℕ → World} (hX : ∀ n, Solution s.P (X n))
    (hY : ∀ n, Solution s.P (Y n)) (Z : ℕ → World) (U I : ℕ → Set ℝ)
    (F : ℕ → ℝ → ℝ) (δ M : ℕ → ℝ) :=
  ∀ n, Step (change s (hX n)) (change s (hY n)) (Z n) (U n) (I n) (F n) n
    (size s.P M n) (error δ n)

theorem Fits.standing (h : Fits s hX hY Z U I F δ M) :
    ∀ᵐ x ∂volume, x ∈ Ico 0 s.P → ∀ᶠ n in atTop,
      Standing (change s (hY n)) (Z n) (U n) (I n) (F n) (error δ n) x := by
  have hh := Prescription.rare fun n =>
    (h n).normals.trans (ENNReal.ofReal_le_ofReal (min_le_right ..))
  filter_upwards [hh] with x hx hc
  exact hx.mono fun _ hn => of_not_not (fun he => hn ⟨hc,he⟩)

theorem Fits.moving (h : Fits s hX hY Z U I F δ M)
    (v : ℕ → Plane) (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ size s.P M n) :
    ∀ᵐ q ∂volume, q ∈ Pilot.cell s.P 0 → ∀ᶠ n in atTop,
      Moving (change s (hY n)) (Z n) (I n) (F n) (error δ n)
        (label (change s (hX n)) (v n) q) (v n) q := by
  let D (n) := {q ∈ Voyage.range s.P (size s.P M n) | ‖v n‖ ≤ size s.P M n ∧
    ¬Moving (change s (hY n)) (Z n) (I n) (F n) (error δ n)
      (label (change s (hX n)) (v n) q) (v n) q}
  have hh (n) : volume (D n) ≤ ENNReal.ofReal (Prescription.tol n) := by
    by_cases hn : ‖v n‖ ≤ size s.P M n
    · apply le_trans _ (((h n).launches (v n) hn).trans
        (ENNReal.ofReal_le_ofReal (min_le_right ..)))
      exact measure_mono fun _ hx => ⟨hx.1,hx.2.2⟩
    simp [D,hn]
  filter_upwards [Prescription.rare hh] with q hq hc
  filter_upwards [hq,hv,Prescription.late s.P |q 1|] with n hn h₁ h₂
  exact of_not_not (fun he => hn ⟨⟨hc,le_max_of_le_right h₂⟩,h₁,he⟩)

end
end Tidal.Arrivals
