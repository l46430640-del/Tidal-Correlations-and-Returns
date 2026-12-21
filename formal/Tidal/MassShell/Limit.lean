import Tidal.MassShell.Orbit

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

abbrev Geodesic (s : Model) (w : State) (x : ℝ → State) :=
  Volterra.Runs (fun t => s.A+t) (fun _ => 1) regular (field s) w x

theorem unique {w : State} {x y : ℝ → State} (hx : Geodesic s w x) (hy : Geodesic s w y) :
    EqOn x y (Ici 0) :=
  hx.unique hy (continuous_const.add continuous_id').continuousOn continuousOn_const
    regular_open (smooth s)

variable (h : Radial s r) (hw : Travel r.o l)
include h

theorem scaled_deriv (ha : a ≠ 0) (z : Space) (ht : 0 ≤ t) :
    HasDerivWithinAt (orbit s r hw a z)
      (field s (s.A+t,orbit s r hw a z t)) (Ici 0) t := by
  obtain ⟨w,he⟩ := (Photon.homothety (abs_ne_zero.mpr ha)).surjective z
  change Photon.scale |a| w = z at he
  subst z
  have hh := (derivative ha (le_add_of_nonneg_right (a := s.A) ht) w).scomp t
    ((hasDerivAt_id' t).const_add s.A)
  rw [one_smul] at hh
  rw [orbit_scaled hw h ha ht]
  exact hh.hasDerivWithinAt.congr (fun _ hu => orbit_scaled hw h ha hu w)
    (orbit_scaled hw h ha ht w)

/-- Taking a limit here uses the smooth physical connection only at
finite times. No terminal differentiability in the mass is needed. -/
theorem limit (hz : z ∈ alive a) (ht : 0 ≤ t) :
    HasDerivWithinAt (orbit s r hw a z)
      (field s (s.A+t,orbit s r hw a z t)) (Ici 0) t := by
  have hp : a ∈ closure ({0}ᶜ : Set ℝ) := by
    by_cases ha : a = 0
    · subst a
      exact mem_closure_iff_nhdsWithin_neBot.mpr (inferInstance : (𝓝[≠] (0:ℝ)).NeBot)
    exact subset_closure ha
  let X := fun p : ℝ × ℝ => (s.A+p.2,orbit s r hw p.1 z p.2)
  apply Photon.rate_limit (x := fun b => orbit s r hw b z) (v := field s ∘ X) ht hp
  · intro u _
    exact (joint s r hw hz u).comp (f := fun b => (b,u)) (x := a) (by fun_prop)
  · have hr : X (a,t) ∈ regular := (inside s r hw hz t).1
    have hc : ContinuousAt X (a,t) :=
      (continuousAt_const.add continuousAt_snd).prodMk (joint s r hw hz t)
    exact ((smooth s).continuousOn.continuousAt (regular_open.mem_nhds hr)).comp hc
  exact fun _ hb _ hu => scaled_deriv h hw hb z hu

theorem runs (hz : z ∈ alive a) :
    Geodesic s (enter s a s.A z) (orbit s r hw a z) := by
  refine ⟨start ..,fun _ ht => (limit h hw hz ht).continuousWithinAt,
    fun t _ => (inside s r hw hz t).1,?_⟩
  intro t ht
  rw [one_smul]
  exact (limit h hw hz ht).mono (Ici_subset_Ici.mpr ht)

end
end Tidal.MassShell
