import Tidal.MassShell.Scaled
import Tidal.MassShell.Flow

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

theorem rescale (s : Model) (p : Point) (v : Velocity) (hb : b ≠ 0) :
    FreeFall.direction s p (velocity (b • v.atAxis)) = FreeFall.direction s p v := by
  simp only [FreeFall.direction,velocity,Pi.smul_apply,smul_eq_mul,Velocity.atAxis,
    mul_div_mul_left _ _ hb]
  congr 1 <;> field_simp

theorem derivative (ha : a ≠ 0) (hT : s.A ≤ T) (z : Space) :
    HasDerivAt (scaled s |a| z) (field s (T,scaled s |a| z T)) T := by
  have hv := FreeFall.free s z.1.1 z.1.2 T hT
  have he : tangent s (T,scaled s |a| z T) = Transport.vector s z.1.1 z.1.2 T :=
    rescale _ _ _ (abs_ne_zero.mpr ha)
  rw [field,he]
  refine HasDerivAt.prodMk hv.2.1 (HasDerivAt.prodMk (hasDerivAt_pi.mpr ?_)
    (hasDerivAt_pi.mpr ?_))
  · intro i
    exact (Transport.dorbit hT z.1.1 z.1.2 i).const_add (z.2 i)
  intro i
  apply ((hv.2.2 i).const_mul |a|).congr_deriv
  simp only [scaled,place,bend_scale,Pi.smul_apply,smul_eq_mul,Velocity.atAxis]
  have := hv.1.1
  have := abs_pos.mpr ha
  field_simp

end
end Tidal.MassShell
