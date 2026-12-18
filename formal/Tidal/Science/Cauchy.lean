import Tidal.Science.Protection
import Tidal.Intrinsic.Momentum

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The intrinsic curvature and both constraint equations computed
directly from the metric and expansion on the common initial torus. -/

open Weaver Intrinsic
namespace Family
variable {δ d C σ l c x ε : ℝ} {u : Flux.Base} {D : Set ℝ}
  (p : Family δ d C σ l c u D)

def extrinsic (ε : ℝ) : Form := fun y => Vacuum.second (p.world ε).g (Data.area u,y)

theorem orthogonal (ε x : ℝ) (i j : Intrinsic.Index) :
    Vacuum.eval (p.world ε).g (Data.area u,x) (triad u c x i) (Frame.space j) =
      if i = j then 1 else 0 := by
  rw [p.geometry.metric _ _ _ (tangential ..),Intrinsic.dual]

theorem constraints (ε x : ℝ) :
    Intrinsic.scalar u c x + Data.defect (p.extrinsic ε x) = 0 ∧
      momentum u c x (p.extrinsic ε) = 0 := by
  have he : p.extrinsic ε = Data.k u l (Data.margin d) ε :=
    funext (p.geometry.second ε)
  rw [he]
  exact ⟨hamiltonian ..,codazzi (Data.nonzero p.selection.base) p.setup.arcs.buffer c l ε x⟩

include p in
theorem scalar_variation :
    Intrinsic.scalar u c (π/2) < Intrinsic.scalar u c 0 := by
  have h : Data.defect (p.extrinsic 0 0) < Data.defect (p.extrinsic 0 (π/2)) :=
    p.geometry.varying 0
  linarith only [h,(p.constraints 0 0).1,(p.constraints 0 (π/2)).1]

end Family

end
end Tidal.Letter
