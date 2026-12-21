import Tidal.Universal.Dense
import Tidal.Universal.Roster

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

structure Family (s : Model) {X Y : ℕ → World} (hX : ∀ n, Solution s.P (X n))
    (hY : ∀ n, Solution s.P (Y n)) (Z : ℕ → World) (U : ℕ → Set ℝ) : Prop where
  background : Prescription.Asymptotic s.A X s.g
  references : Marked.Converges atTop s.A s.K s.b X s.g
  approximation : Prescription.Approximation s.P s.A s.g Y U
  data : Marked.Converges atTop s.A s.K s.b Y s.g
  terminals : ∀ n, Terminal (change s (hY n)) (U n)
  bounded : Uniform s hX
  select : ∃ a : Audience s.P, Selects s hX hY Z U a

theorem Family.realize (h : Family s hX hY Z U) : Realizes s hX hY Z U := by
  obtain ⟨a,ha⟩ := h.select
  intro I F hf δ hδ M
  obtain ⟨u,hu,hh,_⟩ := ha I F hf δ hδ M (fun _ => ∅)
    (fun _ => ⟨isClosed_empty,continuousOn_empty _⟩) (fun _ => 0)
  exact ⟨u,hu,hh⟩

theorem family (h : Fits s hX hY Z U I F δ M)
    (hr : Recurrent s.P I F) (hb : Uniform s hX) (ha : Prescription.Asymptotic s.A X s.g) :
    Family s hX hY Z U :=
  ⟨ha,Marked.geometry s.period s.positive s.solution s.initial hX ha,h.approximation ha,
    h.convergence ha,fun n => (h n).measured,hb,extract h hr hb⟩

theorem radial (s : Model) (hX : ∀ n, Solution s.P (X n)) (hr : ∀ n, Capped s.P s.A (X n) C)
    (ha : Prescription.Asymptotic s.A X s.g) :
    ∃ (Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
      Family s hX hY X U := by
  obtain ⟨I,F,hf,hh⟩ := recurrent s.period
  obtain ⟨Y,U,hY,h⟩ := assign s hX (fun n => (hr n).regular) hf Prescription.tol_pos 0
  exact ⟨Y,U,hY,family h hh (regular hr hX) ha⟩

/-- The approximants and their typical references can be fixed before any
spatial prescription or any tolerance has been specified. -/
theorem ending (hg : Reduced.Radial o κ c θ s.P s.g) (ht : o.a ≤ t)
    (he : Landing.clock o κ t = s.A) :
    ∃ (X Y : ℕ → World) (U : ℕ → Set ℝ), ∃ (hX : ∀ n, Solution s.P (X n)) (hY : ∀ n, Solution s.P (Y n)),
      (∀ n, Prescription.Regular s.P s.A (X n)) ∧ Family s hX hY X U := by
  obtain ⟨X,C,hr,ha⟩ := dense hg ht
  rw [he] at hr ha
  have hX (n) : Solution s.P (X n) := by
    obtain ⟨_,_,_,_,_,h,_⟩ := hr n
    exact h.toSolution
  obtain ⟨Y,U,hY,h⟩ := radial s hX hr ha
  exact ⟨X,Y,U,hX,hY,fun n => (hr n).regular,h⟩

theorem original (h : Typical s) :
    ∃ (Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
      Family s (X := fun _ => s.g) (fun _ => s.solution) hY (fun _ => s.g) U := by
  obtain ⟨o,κ,c,θ,R,hg,hs,he⟩ := h
  exact radial s (X := fun _ => s.g) (fun _ => s.solution) (C := Impulse.cap o κ c)
    (fun _ => ⟨o,κ,c,θ,R,hg,hs,he,le_rfl⟩) (Prescription.reflexive s.g s.A)

theorem starting (h : Homogeneous.Branch s.P s.g) :
    ∃ (Z Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
      (∀ n, Insertion.Source s.P (Z n)) ∧
      Family s (X := fun _ => s.g) (fun _ => s.solution) hY Z U := by
  obtain ⟨I,F,hf,hh⟩ := recurrent s.period
  obtain ⟨Z,Y,U,hY,hs,_,hz⟩ := Arrivals.starting h hf Prescription.tol_pos 0
  exact ⟨Z,Y,U,hY,hs,family hz hh (constant h) (Prescription.reflexive s.g s.A)⟩

end
end Tidal.Universal
