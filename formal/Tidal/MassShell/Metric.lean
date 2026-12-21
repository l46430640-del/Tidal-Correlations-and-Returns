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

theorem smooth_U (s : Model) : ContDiff ℝ ∞ s.U :=
  (s.solution.first.smooth.div_const 2).exp

theorem smooth_V (s : Model) : ContDiff ℝ ∞ s.V :=
  (contDiff_fst.neg.sub (s.solution.first.smooth.div_const 2)).exp

theorem smooth_G (s : Model) : ContDiff ℝ ∞ s.G :=
  contDiff_pi.mp s.field (.inr 0)

theorem smooth_H (s : Model) : ContDiff ℝ ∞ s.H :=
  contDiff_pi.mp s.field (.inr 1)

theorem smooth_rays (s : Model) : ContDiff ℝ ∞ (AreaWave.a s.g.v) :=
  Quadrature.sm_a s.solution.driven

theorem smooth_base (s : Model) : ContDiff ℝ ∞ s.Bx := by
  refine s.smooth_N.div (smooth_rays s) (fun p => ?_)
  rw [← s.light p]
  exact (div_pos (s.Npos p) (s.Bpos p)).ne'

theorem continuous_enter (s : Model) :
    Continuous (fun p : ℝ × ℝ × Space => enter s p.1 p.2.1 p.2.2) := by
  let loc := fun q : ℝ × ℝ × Space => (q.2.1,q.2.2.1.2 0)
  have hl : Continuous loc := by unfold loc; fun_prop
  have h1 : Continuous (fun q : ℝ × ℝ × Space => q.2.2.1.1 0) := by fun_prop
  have h2 : Continuous (fun q : ℝ × ℝ × Space => q.2.2.1.1 1) := by fun_prop
  have h3 : Continuous (fun q : ℝ × ℝ × Space => q.2.2.1.2 1) := by fun_prop
  have hu := h1.div ((smooth_U s).continuous.comp hl) fun _ => (s.Upos _).ne'
  have hv := (h2.sub ((s.solution.second.smooth.continuous.comp hl).mul h1)).div
    ((smooth_V s).continuous.comp hl) fun _ => (s.Vpos _).ne'
  have hs := (h1.mul ((smooth_G s).continuous.comp hl)).add
    (h2.mul ((smooth_H s).continuous.comp hl))
  have hb := (h3.sub hs).div ((smooth_base s).continuous.comp hl) fun _ => (s.Bpos _).ne'
  refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) (continuous_pi ?_))
  intro i
  cases i
  · exact (((continuous_fst.pow 2).add (hu.pow 2)).add (hv.pow 2) |>.add (hb.pow 2)).sqrt
  · exact hu
  · exact hv
  exact hb

end
end Tidal.MassShell
