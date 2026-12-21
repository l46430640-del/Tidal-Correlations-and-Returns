import Tidal.Arrivals.Sequence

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

theorem Fits.approximation (h : Fits s hX hY Z U I F δ M)
    (ha : Prescription.Asymptotic s.A X s.g) :
    Prescription.Approximation s.P s.A s.g Y U := by
  refine ⟨hY,Prescription.diagonal s.solution hX hY ha ?_,
    fun n => (h n).arcs,fun n => (h n).inside,fun n => (h n).physics⟩
  exact fun n => (h n).close.relax (min_le_right ..)

theorem Fits.convergence (h : Fits s hX hY Z U I F δ M)
    (ha : Prescription.Asymptotic s.A X s.g) :
    Marked.Converges atTop s.A s.K s.b Y s.g :=
  Marked.geometry s.period s.positive s.solution s.initial hY (h.approximation ha).convergence

theorem Fits.fixed (h : Fits s hX hY Z U I F δ M) (μ : Plane) :
    ∀ᵐ q ∂volume, q ∈ Pilot.cell s.P 0 → ∀ᶠ n in atTop,
      Moving (change s (hY n)) (Z n) (I n) (F n) (error δ n)
        (label (change s (hX n)) μ q) μ q :=
  h.moving (fun _ => μ) ((Prescription.late s.P ‖μ‖).mono fun _ hv => le_max_of_le_right hv)

theorem Fits.full (h : Fits s hX hY Z U I F δ M) (ha : Prescription.Asymptotic s.A X s.g)
    (he : ∀ᵐ x ∂volume, x ∈ Ico 0 s.P → ∀ᶠ n in atTop, x ∉ I n) :
    Tendsto (fun n => Marked.fraction s.P s.A s.K s.b s.g (U n)) atTop (𝓝 1) ∧
    Tendsto (fun n => Marked.fraction s.P s.A s.K s.b (Y n) (U n)) atTop (𝓝 1) := by
  have hm (n) : MeasurableSet (U n) := by
    obtain ⟨_,_,_,hu⟩ := (h n).arcs
    rw [hu]
    exact MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hh : ∀ᵐ x ∂volume, x ∈ Ico 0 s.P → ∀ᶠ n in atTop, x ∈ U n := by
    filter_upwards [he,h.standing] with x hx hs hc
    exact ((hs hc).and (hx hc)).mono fun _ hn => (hn.1.2 hn.2).self_of_nhds.1
  have hg := Marked.geometry s.period s.positive s.solution s.initial
    (fun _ => s.solution) (Prescription.reflexive s.g s.A)
  exact ⟨hg.fraction s.period s.positive hm hh,(h.convergence ha).fraction s.period s.positive hm hh⟩

end
end Tidal.Arrivals
