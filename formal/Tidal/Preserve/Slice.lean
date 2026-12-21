import Tidal.Preserve.Curvature
import Tidal.Preserve.Sobolev

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Preserve
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity
open scoped ContDiff Classical
variable {s : Model} {p : Point} {K : Set Point} {Y : ℕ → World}
  {hY : ∀ n, Solution s.P (Y n)}

open FreeFall
variable {Z X : ℕ → World} {U : ℕ → Set ℝ}
  {hX : ∀ n, Solution s.P (X n)}

def Sobolev (s : Model) (Y : ℕ → World) :=
  ∀ (v w : Marked.Vector) (k : ℕ),
    Tendsto (fun n => distance (Marked.spatialMetric s.A s.K s.b (Y n) v w)
      (Marked.spatialMetric s.A s.K s.b s.g v w) s.P s.A k) atTop (𝓝 0) ∧
    Tendsto (fun n => distance (Marked.expansion s.A s.K s.b (Y n) v w)
      (Marked.expansion s.A s.K s.b s.g v w) s.P s.A k) atTop (𝓝 0)

theorem slice (h : Marked.Converges atTop s.A s.K s.b Y s.g) : Sobolev s Y :=
  fun v w k => ⟨sobolev (h.metric v w) s.period _ k,sobolev (h.secondForm v w) s.period _ k⟩

/-- Any compact tests of the marked geometry, including all jets
of both curvature scalars, can be imposed together. -/
abbrev Readout := Marked.Readout × (Marked.Directions → ℝ) × (Marked.Directions → ℝ)

def report (s : Model) (p : Point) : Readout :=
  (Marked.readout s.A s.K s.b s.g p,
    fun vs => Stability.partials (fun y => (s.scalar y).re) vs p,
    fun vs => Stability.partials (fun y => (s.scalar y).im) vs p)

theorem joint (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (p : Point) : Tendsto (Function.uncurry fun n => report (change s (hY n)))
      (atTop ×ˢ 𝓝 p) (𝓝 (report s p)) := by
  have hh := Marked.geometry s.period s.positive s.solution s.initial hY ha
  exact (hh.joint p).prodMk_nhds ((tendsto_pi_nhds.mpr
    fun vs => (scalar hY ha Complex.reCLM).near vs p).prodMk_nhds
      (tendsto_pi_nhds.mpr fun vs => (scalar hY ha Complex.imCLM).near vs p))

def Strict (s : Model) (hY : ∀ n, Solution s.P (Y n)) :=
  ∀ K, IsCompact K → ∀ V : Set Readout, (∀ p ∈ K, V ∈ 𝓝 (report s p)) →
    ∀ᶠ n in atTop, ∀ p ∈ K, report (change s (hY n)) p ∈ V

theorem strict (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g) :
    Strict s hY :=
  fun _ hc _ hv => preserve hc (fun p _ => joint hY ha p) hv

theorem finite {ι : Type} [Finite ι] (h : Strict s hY)
    {K : ι → Set Point} {V : ι → Set Readout}
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, ∀ p ∈ K i, V i ∈ 𝓝 (report s p)) :
    ∀ᶠ n in atTop, ∀ i, ∀ p ∈ K i, report (change s (hY n)) p ∈ V i :=
  eventually_all.mpr fun i => h _ (hc i) _ (hv i)

end
end Tidal.Preserve
