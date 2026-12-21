import Tidal.MassShell.Domain
import Tidal.Transport.Flow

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

open FreeFall (track tangentAt)
open Transport (flow position)

def scaled (s : Model) (b : ℝ) (z : Space) (T : ℝ) : State :=
  (track s z.1.1 z.1.2 T,position s z T,b • (tangentAt s z.1.1 z.1.2 T).atAxis)

theorem scaled_past (ha : a ≠ 0) (hT : s.A ≤ T) (z : Space) :
    past a (scaled s |a| z T).2.2 := by
  obtain ⟨hg,he⟩ := (FreeFall.free s z.1.1 z.1.2 T hT).1
  refine ⟨mul_pos (abs_pos.mpr ha) hg,?_⟩
  simp only [scaled,Frame.inner,Pi.smul_apply,smul_eq_mul,Velocity.atAxis]
  rw [show -(a^2) = -(|a|^2) by rw [sq_abs]]
  linear_combination -(|a|^2) * he

theorem data_scaled (s : Model) (b T : ℝ) (z : Space) :
    data s T (scaled s b z T) = Photon.scale b (flow s T z) := by
  let p := (T,track s z.1.1 z.1.2 T)
  let v := tangentAt s z.1.1 z.1.2 T
  have hu : s.U p*v.x = z.1.1 0 ∧ s.V p*v.y+s.g.q p*z.1.1 0 = z.1.1 1 ∧
      s.Bx p*v.b = Transport.kinetic s z.1.1 z.1.2 T := FreeFall.charges s z.1.1 p _
  have h₁ : s.U p*(b*v.x) = b*z.1.1 0 := by rw [mul_left_comm,hu.1]
  have h₂ : s.V p*(b*v.y)+s.g.q p*(b*z.1.1 0) = b*z.1.1 1 := by
    linarith only [congrArg (b * ·) hu.2.1]
  have hm : (![s.U p*(b*v.x),s.V p*(b*v.y)+s.g.q p*(s.U p*(b*v.x))] : Plane) = b • z.1.1 := by
    rw [h₁,h₂]
    ext i; fin_cases i <;> rfl
  refine Prod.ext (Prod.ext hm ?_) rfl
  ext i
  fin_cases i
  · rfl
  change s.Bx p*(b*v.b)+Marked.pairing ![s.U p*(b*v.x),s.V p*(b*v.y)+s.g.q p*(s.U p*(b*v.x))] (Transport.current s T p.2) =
    b*(Transport.kinetic s z.1.1 z.1.2 T + Marked.pairing z.1.1 (Transport.current s T p.2))
  rw [hm,mul_left_comm,hu.2.2]
  simp only [Marked.pairing,Pi.smul_apply,smul_eq_mul]
  ring

theorem enter_scaled (ha : a ≠ 0) (hT : s.A ≤ T) (z : Space) :
    enter s a T (Photon.scale |a| (flow s T z)) = scaled s |a| z T := by
  rw [← data_scaled,enter_data s _ (scaled_past ha hT z)]

end
end Tidal.MassShell
