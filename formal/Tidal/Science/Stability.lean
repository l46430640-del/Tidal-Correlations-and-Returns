import Tidal.Science.Family
import Tidal.Stability.Curvature

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The changes in statistics occur despite uniform control in
every finite spacetime derivative on compact time intervals. -/

namespace Family
variable {δ d C σ l c K : ℝ} {u : Flux.Base} {D : Set ℝ}
  (p : Family δ d C σ l c u D)

def field (ε : ℝ) := Weaver.plane (p.world ε).g

structure FiniteSlabs : Prop where
  control : ∀ vs, Stability.Uniform (fun ε => Stability.iter (p.field ε) vs)
  unique : ∀ ε, ∀ z : Vacuum.World u c l (Data.margin d) ε,
    Weaver.plane z.g = p.field ε ∧
    ∀ q : Weaver.Point, 0 < q.1 → Vacuum.eval z.g q = Vacuum.eval (p.world ε).g q
  metric : ∀ v w : Frame.Vector, Stability.Regular (fun ε q =>
    let e := Vacuum.eval (p.world ε).g (Weaver.radius q)
    Frame.inner (e v) (e w))
  curvature : ∀ K > (0:ℝ), ∀ i j k m, Stability.Regular (fun ε q =>
    Symmetry.tensor (Symmetry.withTwist (p.world ε).g K) K (Weaver.radius q) i j k m)

theorem finite_slabs : p.FiniteSlabs :=
  ⟨(Stability.curve p.setup.arcs.buffer p.world).derivatives,
    fun ε z => ⟨Stability.same z (p.world ε),Stability.same_metric z (p.world ε)⟩,
    Stability.metric p.world p.setup.arcs.buffer,
    fun _ hk => Stability.curvature p.world p.setup.arcs.buffer hk⟩

end Family

end
end Tidal.Letter
