import Tidal.Arrivals.Limits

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

/-- Both the requested region and the function may change arbitrarily.
The radial reference at stage n can also be chosen in advance. -/
theorem assign (s : Model) (hX : ∀ n, Solution s.P (X n))
    (hr : ∀ n, Prescription.Regular s.P s.A (X n))
    (hf : ∀ n, Request (I n) (F n)) (hδ : ∀ n, 0 < δ n) (M : ℕ → ℝ) :
    ∃ (Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n), Fits s hX hY X U I F δ M := by
  have hh (n) : ∃ G J, ∃ hG : Solution s.P G,
      Step (change s (hX n)) (change s hG) (X n) J (I n) (F n) n
        (size s.P M n) (error δ n) := by
    obtain ⟨B,hB⟩ := cover (change s (hX n)) (size s.P M n)
    exact regular (s := change s (hX n)) (hr n) (hf n) hB (lt_min (hδ n) (Prescription.tol_pos n)) n
  choose Y U H ht using hh
  exact ⟨Y,U,H,ht⟩

theorem original (h : Typical s) (hf : ∀ n, Request (I n) (F n))
    (hδ : ∀ n, 0 < δ n) (M : ℕ → ℝ) :
    ∃ (Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
      Marked.Converges atTop s.A s.K s.b Y s.g ∧
      Fits s (X := fun _ => s.g) (fun _ => s.solution) hY (fun _ => s.g) U I F δ M := by
  obtain ⟨Y,U,H,hh⟩ := assign s (X := fun _ => s.g) (fun _ => s.solution) (fun _ => h) hf hδ M
  exact ⟨Y,U,H,hh.convergence (Prescription.reflexive s.g s.A),hh⟩

theorem ending (hg : Reduced.Radial o κ c θ s.P s.g) (ht : o.a ≤ t)
    (he : Landing.clock o κ t = s.A) (hf : ∀ n, Request (I n) (F n))
    (hδ : ∀ n, 0 < δ n) (M : ℕ → ℝ) :
    ∃ (X Y : ℕ → World) (U : ℕ → Set ℝ), ∃ (hX : ∀ n, Solution s.P (X n)) (hY : ∀ n, Solution s.P (Y n)),
      (∀ n, Prescription.Regular s.P s.A (X n)) ∧
      Prescription.Asymptotic s.A X s.g ∧
      Marked.Converges atTop s.A s.K s.b X s.g ∧
      Marked.Converges atTop s.A s.K s.b Y s.g ∧
      Fits s hX hY X U I F δ M := by
  obtain ⟨X,hr,ha⟩ := Prescription.approximate hg ht
  rw [he] at hr ha
  have hX (n) : Solution s.P (X n) := by
    obtain ⟨_,_,_,_,_,hh,_⟩ := hr n
    exact hh.toSolution
  obtain ⟨Y,U,hY,h⟩ := assign s hX hr hf hδ M
  exact ⟨X,Y,U,hX,hY,hr,ha,Marked.geometry s.period s.positive s.solution s.initial hX ha,
    h.convergence ha,h⟩

theorem starting (h : Homogeneous.Branch s.P s.g) (hf : ∀ n, Request (I n) (F n))
    (hδ : ∀ n, 0 < δ n) (M : ℕ → ℝ) :
    ∃ (Z Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
      (∀ n, Insertion.Source s.P (Z n)) ∧
      Marked.Converges atTop s.A s.K s.b Y s.g ∧
      Fits s (X := fun _ => s.g) (fun _ => s.solution) hY Z U I F δ M := by
  have hh (n) : ∃ W G J, ∃ hG : Solution s.P G, Insertion.Source s.P W ∧
      Step s (change s hG) W J (I n) (F n) n (size s.P M n) (error δ n) := by
    obtain ⟨B,hB⟩ := cover s (size s.P M n)
    exact inserted h (hf n) hB (lt_min (hδ n) (Prescription.tol_pos n)) n
  choose Z Y U H hs ht using hh
  have hv : Fits s (X := fun _ => s.g) (fun _ => s.solution) H Z U I F δ M := ht
  exact ⟨Z,Y,U,H,hs,hv.convergence (Prescription.reflexive s.g s.A),hv⟩

end
end Tidal.Arrivals
