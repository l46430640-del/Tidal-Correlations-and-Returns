import Tidal.Transport.Periodic
import Tidal.Transport.Homeo

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

variable {B D L M : ℝ} {U : Set Space} {f : ℝ → ℝ}

open Pilot (jump Deck)
variable {k : ℤ}

def translate (P : ℝ) (k : ℤ) (a : Plane) (z : Space) : Space :=
  ((z.1.1,z.1.2+jump P k),z.2+a)

def DeckMap (P : ℝ) (M : Space → Space) :=
  ∀ k a z, M (translate P k a z) = translate P k a (M z)

theorem DeckMap.inverse {P : ℝ} {M : Space → Space} (h : DeckMap P M)
    (hi : Function.Bijective M) : DeckMap P (Function.invFun M) := by
  intro k a z
  apply hi.1
  rw [Function.invFun_eq (hi.2 _),h,Function.invFun_eq (hi.2 _)]

theorem flow_deck (hT : s.A ≤ T) : DeckMap s.P (flow s T) := by
  intro k a z
  refine Prod.ext (Prod.ext rfl (evolve_deck hT _ _ _)) ?_
  ext i
  change (z.2 i+a i)+orbit s z.1.1 (z.1.2+jump s.P k) i T =
    (z.2 i+orbit s z.1.1 z.1.2 i T)+a i
  rw [orbit_add,add_right_comm]

theorem duration_deck (s : Model) (k : ℤ) (a : Plane) (z : Space) :
    duration s (translate s.P k a z) = duration s z := by
  simp only [duration,age,translate,elapsed_add]

theorem deck_slice {P : ℝ} {M : Space → Space} (h : DeckMap P M) (μ : Plane) :
    Deck P (slice M μ) := by
  intro q k
  have he := h k 0 ((μ,q),0)
  rw [show translate P k 0 ((μ,q),0) = ((μ,q+jump P k),0) by simp [translate]] at he
  exact congrArg (fun z => z.1.2) he

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem finish_deck : DeckMap s.P (finish s) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  intro k a z
  apply tendsto_nhds_unique (h.ends hw g _).1
  have hc : Continuous (translate s.P k a) := by unfold translate; fun_prop
  apply ((hc.tendsto _).comp (h.ends hw g z).1).congr'
  filter_upwards [eventually_ge_atTop s.A] with T hT
  exact (flow_deck hT k a z).symm

theorem end_deck (μ : Plane) : Deck s.P (endPlane s μ) := by
  have he : endPlane s μ = slice (finish s) μ := by
    funext q
    rw [slice,(h.coordinates hw _).1]
  rw [he]
  exact deck_slice (h.finish_deck hw) μ

end Radial

end
end Tidal.Transport
