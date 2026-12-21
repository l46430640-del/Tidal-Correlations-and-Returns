import Tidal.CausalMap.Massive
import Tidal.Transport.Distance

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

def time (s : Model) (r : Reference) (l t : ℝ) : unitInterval :=
  projIcc (0:ℝ) 1 zero_le_one (exp r.κ*(∫ u in s.A..s.A+t, Reduced.rays s.g u)/l)

theorem start_time (s : Model) (r : Reference) (l : ℝ) : time s r l 0 = 0 := by
  simp only [time,add_zero,intervalIntegral.integral_same,mul_zero,zero_div]
  exact projIcc_val _ 0

theorem continuous_time (s : Model) (r : Reference) (l : ℝ) : Continuous (time s r l) := by
  have hc := Reduced.rays_cont s.solution
  have hi : Continuous (fun y => ∫ u in s.A..y, Reduced.rays s.g u) := by
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    exact (intervalIntegral.integral_hasDerivAt_right (a := s.A) (b := y)
      (hc.intervalIntegrable ..) (hc.stronglyMeasurableAtFilter ..) hc.continuousAt).continuousAt
  exact continuous_projIcc.comp ((continuous_const.mul
    (hi.comp (continuous_const.add continuous_id'))).div_const _)

variable (h : Radial s r) (hw : Travel r.o l)
include h

theorem at_time (ht : 0 ≤ t) :
    time s r l t = Photon.epoch r.o l (r.time (s.A+t)) := by
  simp only [time,Photon.epoch,Photon.dial,Optical.fraction,id_eq,
    h.light (h.nonneg _),h.earlier (le_add_of_nonneg_right ht)]

include hw in
theorem last_time : Tendsto (time s r l) atTop (𝓝 1) := by
  apply ((Photon.epoch_limit hw).comp (r.time_late.comp
    (tendsto_atTop_add_const_left _ _ tendsto_id))).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  exact (at_time h hu).symm

theorem scaled_flow (ha : a ≠ 0) (ht : 0 ≤ t) (z : Space) :
    CausalMap.forward s r hw (time s r l t) a (Photon.scale |a| z) =
      Photon.scale |a| (Transport.flow s (s.A+t) z) := by
  have hn := h.nonneg (s.A+t)
  have hm := (Photon.dial_clock hw).range hn
  let u : unitInterval := ⟨_,hm.1,hm.2.le⟩
  have hu : Photon.epoch r.o l (r.time (s.A+t)) = u := projIcc_val _ u
  rw [at_time h ht,hu,CausalMap.massive h hw ha hn (show Photon.dial _ _ _ = u from rfl),
    h.earlier (le_add_of_nonneg_right ht)]

end
end Tidal.MassShell
