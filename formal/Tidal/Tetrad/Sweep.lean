import Tidal.Tetrad.Population
import Tidal.MotionPeak.Agreement
import Tidal.MotionPeak.Pair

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

def date (r : Reference) (d t : ℝ) := r.clock (t+d)
def view (r : Reference) (d : ℝ) (γ : ℝ → ℝ) (t : ℝ) := r.angle (γ (date r d t))
def size (s : Model) (γ : ℝ → ℝ) (T : ℝ) := s.U (T,γ T)
def scalar (M : Mat) := Passage.quotient (Matrix.trace (M ^ 2))
def parameter (M : Mat) := Panorama.parameter (Panorama.fromInvariant (scalar M))

variable (h : Radial s r) (f : Later r.o a.o d)
include f

theorem clock (ht : 0 ≤ t) : date r d t = a.o.T t+r.κ :=
  congrArg (· + r.κ) (congrFun (f.translate ht) 0).symm

include h

theorem length (ht : 0 ≤ t) (γ : ℝ → ℝ) :
    size s γ (date r d t) = MotionPeak.length a.o (view r d γ) t := by
  rw [MotionPeak.length,Chronicles.Device.height f ht]
  exact (h.potentials (add_nonneg ht f.time) _).1.symm

theorem scalar_eq (ht : 0 ≤ t) (x : ℝ) (he : Ortho e) :
    scalar (s.rest (date r d t,x) e) = MotionPeak.scalar a.o t (r.angle x) := by
  have hc := h.copy (add_nonneg ht f.time) x
  have h₁ : scalar (s.rest (r.site (t+d) x) e) = Passage.quotient (s.scalar (r.site (t+d) x)) := by
    rw [scalar,Passage.quotient,s.imaginary _ he,s.trace_power _ he,(Gauge.coordinates he _).1]
    rfl
  change scalar (s.rest (r.site (t+d) x) e) = _
  rw [h₁,hc.quotient,MotionPeak.scalar,Rigidity.scalar,Rigidity.scalar,f.pose ht,f.lapse ht]

theorem ratio (ht : 0 ≤ t) (x : ℝ) :
    Optics.balance (s.physical (date r d t,x)) = Optics.balance (Surge.observation a.o t (r.angle x)) := by
  have hc := h.copy (add_nonneg ht f.time) x
  change Optics.balance (s.physical (r.site (t+d) x)) = _
  rw [hc.normal_ratio,Surge.observation,Surge.observation,f.pose ht,f.lapse ht]

theorem maximum (ht : 0 < t) (γ : ℝ → ℝ) :
    IsLocalMax (size s γ) (date r d t) ↔ IsLocalMax (MotionPeak.length a.o (view r d γ)) t := by
  have hi : r.o.a < t+d := h.zero.trans_lt (add_pos_of_pos_of_nonneg ht f.time)
  constructor
  · intro hm
    have hc : Tendsto (date r d) (𝓝 t) (𝓝 (date r d t)) :=
      (Reference.clock_diff hi.le).continuousAt.tendsto.comp
        ((continuousAt_id' (y := t)).tendsto.add_const d)
    filter_upwards [hc.eventually hm,eventually_gt_nhds ht] with u hu hp
    rw [← length h f hp.le,← length h f ht.le]
    exact hu
  intro hm
  have hc : Tendsto (fun T => r.time T-d) (𝓝 (date r d t)) (𝓝 t) := by
    simpa only [date,Reference.left hi.le,add_sub_cancel_right] using
      (r.continuous_time.tendsto (date r d t)).sub_const d
  have ha : r.clock r.o.a < date r d t := r.order (mem_Ici.mpr le_rfl) hi.le hi
  filter_upwards [hc.eventually hm,hc.eventually (eventually_gt_nhds ht),eventually_gt_nhds ha]
    with T hT hp hu
  change 0 < r.time T-d at hp
  change MotionPeak.length a.o (view r d γ) (r.time T-d) ≤ _ at hT
  rw [← length h f hp.le,← length h f ht.le,date,sub_add_cancel,Reference.right hu.le] at hT
  exact hT

end
end Tidal.Tetrad
