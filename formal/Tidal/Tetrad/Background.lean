import Tidal.Tetrad.Sweep
import Tidal.Science.Background
import Tidal.Science.Signal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

open Shadow Pulse Generic
variable {a : Train} {A y : ℝ} {b : Letter.Logbook A C y}

variable {i : ℕ} {β δ η θ u : ℝ} {γ : ℝ → ℝ} {w : ℝ → Velocity}

open Letter
variable {g : Weaver.Metric} {W P : Mat} {σ D ε c : ℝ}

/-- A normalized radial logbook is realized by an unperturbed
periodic vacuum metric, independently of its spatial phase. -/
theorem realize (b : Logbook A C y) : ∃ g, Actual g b := by
  let o := b.a.o
  let u : Flux.Base := ![o.T 0,o.p 0,log (o.φ 0)]
  let l := log (o.n 0)
  have ha : Selection.Launch b.a (Selection.datum u l) := by
    refine ⟨b.geodesic.zero,b.track.launch.trans b.geodesic.zero,?_⟩
    rw [Selection.datum_eq,Turn.State.chart,b.zero]
    rfl
  have hp : u 1 ≠ 0 := by
    have hx := Flux.active_chart b.geodesic.zero le_rfl
    rw [ha.chart_zero] at hx
    intro he
    simp [Flux.Active,Selection.datum_eq,Turn.State.j,he] at hx
  obtain ⟨z⟩ := Vacuum.worlds hp one_pos 0 l
  have h : Domain.patch (z 0).space b.a.o 0 b.θ := fun _ _ =>
    Eventually.of_forall fun _ ht => original (z 0).evolves ha b.track.tail ht _
  exact ⟨(z 0).g,Vacuum.fall (z 0).regular h b.geodesic,
    fun _ ht => Vacuum.measures (z 0).regular h b.geodesic ht⟩

theorem sample (p : Actual g b) (ht : 0 ≤ t) :
    (Axes.standard b).matrix g t = b.tide t := p.measurement t ht

theorem weyl (p : Actual g b) (ht : 0 ≤ t) :
    (Axes.standard b).weyl g (b.age t) = b.tide t := by
  rw [Axes.weyl,b.at_age ht,sample p ht]

end
end Tidal.Tetrad
