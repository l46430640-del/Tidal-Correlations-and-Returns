import Tidal.Universal.Transfer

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

def Uniform (s : Model) {X : ℕ → World} (hX : ∀ n, Solution s.P (X n)) :=
  ∀ L, ∃ D : ℝ, 0 ≤ D ∧ ∀ n, Bounded (change s (hX n)) L D

def Realizes (s : Model) {X Y : ℕ → World} (hX : ∀ n, Solution s.P (X n))
    (hY : ∀ n, Solution s.P (Y n)) (Z : ℕ → World) (U : ℕ → Set ℝ) :=
  ∀ (I : ℕ → Set ℝ) (F : ℕ → ℝ → ℝ), (∀ n, Request (I n) (F n)) →
    ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → ∀ M : ℕ → ℝ, ∃ u : ℕ → ℕ, StrictMono u ∧
      Fits s (X := X ∘ u) (Y := Y ∘ u) (fun n => hX (u n)) (fun n => hY (u n))
        (Z ∘ u) (U ∘ u) I F δ M

theorem increasing {V : ℕ → ℕ → Prop} (h : ∀ j k : ℕ, ∃ n ≥ k, V j n) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ j, V j (u j) := by
  choose a ha hb using h
  let u : ℕ → ℕ := Nat.rec (a 0 0) (fun j i => a (j+1) (i+1))
  refine ⟨u,strictMono_nat_of_lt_succ fun j => ha (j+1) (u j+1),fun j => ?_⟩
  cases j with
  | zero => exact hb 0 0
  | succ i => exact hb (i+1) (u i+1)

theorem allowance (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ ρ > (0:ℝ), ∀ v : ℝ≥0∞, v ≤ ENNReal.ofReal ρ →
      v ≤ ENNReal.ofReal (ε/2) ∧ v * ENNReal.ofReal (2*D) ≤ ENNReal.ofReal (ε/2) := by
  obtain ⟨ρ,hρ,h⟩ := exists_between (show 0 < ε / 2 / (1+2*D) by positivity)
  rw [lt_div_iff₀ (by positivity),mul_add,mul_one] at h
  have hh : 0 ≤ ρ*(2*D) := by positivity
  refine ⟨ρ,hρ,fun v hv => ⟨hv.trans (ENNReal.ofReal_le_ofReal (by linarith)),?_⟩⟩
  apply le_trans (mul_le_mul' hv le_rfl)
  rw [← ENNReal.ofReal_mul hρ.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end
end Tidal.Universal
