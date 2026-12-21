import Tidal.Preserve.Trace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Preserve
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity
open scoped ContDiff Classical
variable {s : Model} {p : Point} {K : Set Point} {Y : ℕ → World}
  {hY : ∀ n, Solution s.P (Y n)}

open Reduced Tidal.Frame FreeFall
open Stability (Levels layer smooth_layer)

def rankTwo (s : Model) :=
  independent (fun p => (s.scalar p).re) (fun p => (s.scalar p).im)

theorem scalar (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (L : ℂ →L[ℝ] ℝ) :
    SmoothLimit atTop (fun n => L ∘ (change s (hY n)).scalar) (L ∘ s.scalar) := by
  have hh := observe hY ha (L.contDiff.comp (smooth_value s))
  have hv (m : Model) : value m.K ∘ read m = m.scalar := funext (value_eq m)
  simp_rw [Function.comp_assoc] at hh
  have he (n : ℕ) : value s.K ∘ read (change s (hY n)) = (change s (hY n)).scalar :=
    hv _
  simp_rw [he,hv s] at hh
  exact hh

theorem rank_stable (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (hc : IsCompact K) (hi : ∀ p ∈ K, rankTwo s p) :
    ∀ᶠ n in atTop, ∀ p ∈ K, rankTwo (change s (hY n)) p :=
  rank (scalar hY ha Complex.reCLM) (scalar hY ha Complex.imCLM) hc hi

end
end Tidal.Preserve
