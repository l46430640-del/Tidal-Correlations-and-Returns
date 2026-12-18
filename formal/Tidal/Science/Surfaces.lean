import Tidal.Science.Travel
import Tidal.Sheets.Cones

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Both families of cuts as smooth hypersurfaces on the two common
causal regions. No regularity of the test paths is used beyond absolute
continuity with causal tangent almost everywhere. -/

open Sheets Data Selection
namespace Family
variable {δ d C σ l c ε : ℝ} {u : Flux.Base} {D : Set ℝ}
  (p : Family δ d C σ l c u D)

theorem verified (ε : ℝ) (j : ℕ) : Verified (p.f ε) j (margin d) :=
  p.setup.accurate _ (controlled p.setup.family (p.selection.all ε) (p.train ε).1)
    (p.train ε).1.T_eq.symm j

theorem surfaces (ε : ℝ) :
    (∀ j b, present (p.f 0) j b → Surface (p.world ε).g (p.f 0) j b 1 (margin d)) ∧
    (ε = 0 ∨ ε ∈ D → ∀ j b, present (p.f ε) j b →
      Surface (p.world ε).g (p.f ε) j b (-1) (margin d)) :=
  ⟨fun j _ => surface (p.window ε) (p.verified 0 j),
    fun h j _ => surface (p.second_window h) (p.verified ε j)⟩

end Family

end
end Tidal.Letter
