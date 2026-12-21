import Tidal.Universal.Mesh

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

def digit (q : ℚ) : ℝ := if 1 ≤ (q:ℝ) then q else 0

theorem digit_range (q : ℚ) : digit q = 0 ∨ 1 ≤ digit q := by
  unfold digit
  split
  · exact .inr ‹_›
  exact .inl rfl

theorem programme :
    ∃ w : ℕ → ℝ, (∀ j, w j = 0 ∨ 1 ≤ w j) ∧
      ∀ p : Mesh, ∃ᶠ n in atTop, ∀ i : Fin p.1, w (n+i) = digit (p.2 i) := by
  obtain ⟨v,hv⟩ := catalogue
  let b : ℕ → ℕ := Nat.rec 0 (fun n k => k + (v n).1 + 1)
  have hb : StrictMono b := strictMono_nat_of_lt_succ fun n => by
    change b n < b n + (v n).1 + 1
    omega
  have left {n m : ℕ} (hn : n < m) (i : Fin (v n).1) :
      b n+i < b m := by
    have hi : b n + (v n).1 + 1 ≤ b m := hb.monotone (Nat.succ_le_of_lt hn)
    omega
  have h (j : ℕ) : ∃ q : ℚ, ∀ n (i : Fin (v n).1), j = b n+i → q = (v n).2 i := by
    by_cases hh : ∃ n, ∃ i : Fin (v n).1, j = b n+i
    · obtain ⟨m,k,rfl⟩ := hh
      refine ⟨(v m).2 k,fun n i he => ?_⟩
      rcases lt_trichotomy m n with hm|rfl|hm
      · exact False.elim (by have := left hm k; omega)
      · rw [Fin.ext (Nat.add_left_cancel he)]
      exact False.elim (by have := left hm i; omega)
    exact ⟨0,fun n i he => (hh ⟨n,i,he⟩).elim⟩
  choose q hq using h
  refine ⟨fun j => digit (q j),fun _ => digit_range _,fun p => frequently_atTop.mpr fun k => ?_⟩
  obtain ⟨n,hn,rfl⟩ := hv p k
  exact ⟨b n,hn.trans (hb.id_le n),fun i => congrArg digit (hq _ n i rfl)⟩

end
end Tidal.Universal
