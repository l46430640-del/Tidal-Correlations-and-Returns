import Tidal.MassShell.Law
import Tidal.MassShell.Clock
import Tidal.CausalMap.Joint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MassShell
noncomputable section
open scoped NNReal

open Weaver (Point)
open Real Geometry Replica Tidal.Frame Frame.Axis
open Pilot (Plane)
open Scattering (Space)
open Photon (alive)
open Optical (Travel)
open Transport (Radial)
open Particle (Velocity acceleration)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {a b l t T : ℝ} {z : Space}

variable (s r) (hw : Travel r.o l)

def orbit (a : ℝ) (z : Space) (t : ℝ) : State :=
  enter s a (s.A+t) (CausalMap.forward s r hw (time s r l t) a z)

theorem start (a : ℝ) (z : Space) : orbit s r hw a z 0 = enter s a s.A z := by
  simp [orbit,start_time,CausalMap.forward,CausalMap.conjugate,Photon.evolve,Photon.send,
    Transport.decode_encode]

theorem inside (hz : z ∈ alive a) (t : ℝ) : past a (orbit s r hw a z t).2.2 :=
  past_of_live s _ ((CausalMap.live s r hw _ a z).mpr hz)

theorem joint (hz : z ∈ alive a) (t : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => orbit s r hw q.1 z q.2) (a,t) := by
  let p := fun q : ℝ × ℝ => (time s r l q.2,q.1,z)
  have hp : Continuous p := ((continuous_time s r l).comp continuous_snd).prodMk
    (continuous_fst.prodMk continuous_const)
  have hh := (CausalMap.continuous s r hw (time s r l t) hz).comp
    (x := (a,t)) (f := p) hp.continuousAt
  let g := fun q : ℝ × ℝ => (q.1,s.A+q.2,Photon.varies (CausalMap.forward s r hw) (p q))
  have hg : ContinuousAt g (a,t) :=
    continuousAt_fst.prodMk ((continuousAt_const.add continuousAt_snd).prodMk hh)
  change ContinuousAt ((fun q : ℝ × ℝ × Space => enter s q.1 q.2.1 q.2.2) ∘ g) (a,t)
  exact (continuous_enter s).continuousAt.comp hg

variable {s r} (h : Radial s r)
include h

theorem orbit_scaled (ha : a ≠ 0) (ht : 0 ≤ t) (z : Space) :
    orbit s r hw a (Photon.scale |a| z) t = scaled s |a| z (s.A+t) := by
  rw [orbit,scaled_flow h hw ha ht,enter_scaled ha (le_add_of_nonneg_right ht)]

theorem ending (hz : z ∈ alive a) :
    Tendsto (fun t => data s (s.A+t) (orbit s r hw a z t)) atTop
      (𝓝 (CausalMap.forward s r hw 1 a z)) := by
  simp only [orbit,data_enter]
  let g := fun t => (time s r l t,a,z)
  have hg : Tendsto g atTop (𝓝 ((1:unitInterval),a,z)) :=
    (last_time h hw).prodMk_nhds tendsto_const_nhds
  change Tendsto (Photon.varies (CausalMap.forward s r hw) ∘ g) atTop
    (𝓝 (Photon.varies (CausalMap.forward s r hw) (1,a,z)))
  exact (CausalMap.continuous s r hw 1 hz).tendsto.comp hg

end
end Tidal.MassShell
