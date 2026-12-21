import Tidal.FreeFall.Tangent
import Tidal.MassShell.Metric
import Tidal.MassShell.Connection
import Tidal.MassShell.Domain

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

abbrev Input := ℝ × State
def regular := {p : Input | 0 < p.2.2.2 O}
def place (p : Input) : Point := (p.1,p.2.1)
def tangent (s : Model) (p : Input) :=
  FreeFall.direction s (place p) (velocity p.2.2.2)

/-- The spacetime geodesic equation in the orthonormal frame, with
log inverse area as parameter. The field has no mass parameter. -/
def field (s : Model) (p : Input) : State :=
  ((tangent s p).b, ![(tangent s p).x,(tangent s p).y],
    fun i => bend s i (place p) p.2.2.2 / p.2.2.2 O)

theorem regular_open : IsOpen regular := isOpen_lt continuous_const (by fun_prop)

theorem smooth (s : Model) : ContDiffOn ℝ ∞ (field s) regular := by
  have hp : ContDiff ℝ ∞ place := by unfold place; fun_prop
  have hv (i : Axis) : ContDiff ℝ ∞ (fun p : Input => p.2.2.2 i) := by fun_prop
  intro p h
  have ho : p.2.2.2 O ≠ 0 := (show 0 < p.2.2.2 O from h).ne'
  have ht := (s.smooth_N.comp hp).contDiffAt.div (hv O).contDiffAt ho
  have hb := ((smooth_rays s).comp hp).contDiffAt.mul
    ((hv B).contDiffAt.div (hv O).contDiffAt ho)
  have hx := (ht.mul (((hv X).contDiffAt.div ((smooth_U s).comp hp).contDiffAt
      (s.Upos _).ne').sub ((((s.solution.second.smooth.comp hp).contDiffAt.mul
        (hv Y).contDiffAt).div ((smooth_V s).comp hp).contDiffAt (s.Vpos _).ne')))).sub
    (((smooth_G s).comp hp).contDiffAt.mul hb)
  have hy := ((ht.mul (hv Y).contDiffAt).div ((smooth_V s).comp hp).contDiffAt
    (s.Vpos _).ne').sub (((smooth_H s).comp hp).contDiffAt.mul hb)
  refine ContDiffWithinAt.prodMk hb.contDiffWithinAt (ContDiffWithinAt.prodMk
    (contDiffWithinAt_pi.mpr ?_) (contDiffWithinAt_pi.mpr ?_))
  · intro i; fin_cases i
    · exact hx.contDiffWithinAt
    exact hy.contDiffWithinAt
  intro i
  have hh : ContDiff ℝ ∞ (fun q : Input => (place q,q.2.2.2)) :=
    hp.prodMk (by fun_prop)
  exact (((bend_smooth s i).comp hh).contDiffAt.div (hv O).contDiffAt ho).contDiffWithinAt

end
end Tidal.MassShell
