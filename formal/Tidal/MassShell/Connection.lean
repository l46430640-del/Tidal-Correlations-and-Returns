import Tidal.MassShell.Frame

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

theorem gamma_smooth (s : Model) (i j k : Axis) :
    ContDiff ℝ ∞ (fun p => Frame.gamma (s.rates p) i j k) := by
  have he : ContDiff ℝ ∞ (fun q : Endpoint.Probe => Frame.gamma (Endpoint.frame q).u i j k) := by
    cases i <;> cases j <;> cases k <;>
      simp only [Frame.gamma,tr,Endpoint.frame,Vacuum.full,Vacuum.form] <;> fun_prop
  have hh : (fun p => Frame.gamma (s.rates p) i j k) =
      (fun q : Endpoint.Probe => Frame.gamma (Endpoint.frame q).u i j k) ∘ s.probe := by
    ext p
    exact congrArg (fun v : Frame.Jet => Frame.gamma v.u i j k) (s.reading p)
  rw [hh]
  exact he.comp s.smooth_probe

def bend (s : Model) (i : Axis) (p : Point) (v : Four) :=
  -contract fun j => contract fun k => Frame.gamma (s.rates p) j k i*v j*v k

theorem bend_eq (s : Model) (p : Point) (v : Four) (i : Axis) :
    bend s i p v = acceleration (s.rates p) (velocity v) i := by
  simp only [Particle.acceleration,at_axis,bend]

theorem bend_smooth (s : Model) (i : Axis) :
    ContDiff ℝ ∞ (Function.uncurry (bend s i)) := by
  have hh (j k : Axis) : ContDiff ℝ ∞ (fun q : Point × Four =>
      Frame.gamma (s.rates q.1) j k i * q.2 j * q.2 k) :=
    ((gamma_smooth s j k i).comp contDiff_fst).mul (by fun_prop) |>.mul (by fun_prop)
  have hk (j : Axis) := ((hh j O).add (hh j X)).add (hh j Y) |>.add (hh j B)
  exact (((hk O).add (hk X)).add (hk Y) |>.add (hk B)).neg

theorem bend_scale (s : Model) (p : Point) (v : Velocity) (b : ℝ) (i : Axis) :
    bend s i p (b • v.atAxis) = b^2*acceleration (s.rates p) v i := by
  simp only [bend,contract,Particle.acceleration,Pi.smul_apply,smul_eq_mul]
  ring

end
end Tidal.MassShell
