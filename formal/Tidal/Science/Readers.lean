import Tidal.Science.Cubic

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Full-measure set of velocities independent of position, geometry
and perturbation. Parametrize the unit hyperboloid by its three
spatial components. -/

open Particle
def direction (z : ℝ × ℝ × ℝ) : Velocity :=
  ⟨√(1+z.1^2+z.2.1^2+z.2.2^2),z.1,z.2.1,z.2.2⟩

theorem unit_direction (z : ℝ × ℝ × ℝ) : (direction z).unit :=
  ⟨Real.sqrt_pos.mpr (by positivity),Real.sq_sqrt (by positivity)⟩

theorem all_directions (v : Velocity) (h : v.unit) : direction (v.x,v.y,v.b) = v := by
  obtain ⟨g,x,y,z⟩ := v
  obtain ⟨hp,he⟩ := h
  dsimp only at hp he
  simp only [direction,← he,Real.sqrt_sq hp.le]

theorem oblique_ae : ∀ᵐ z ∂volume, oblique (direction z) := by
  have ht : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz using .inl hz

variable {g : Weaver.Metric} {A C x y : ℝ} {b : Logbook A C x} {d : Logbook A C y}

/-- The two readings need not be obtained using the same choice
of handedness or spatial axes, even on one worldline. -/
theorem Actual.two_cuts (p : Actual g b) (q : Actual g d) (u : Axes b) (v : Axes d)
    (i j : ℕ) : crosscheck b d i j =
      Calibration.residual (-(u.signal g (b.pulse (b.j i))).re) (v.signal g (d.beat j)).re := by
  rw [crosscheck,(p.precursor u i).2.1,(q.precursor v j).2.2]

structure Observed (g : Weaver.Metric) (b : Logbook A C x) (z : ℝ) (v : Velocity) : Prop
    extends Actual g b where
  geometry : Weaver.Cylinder g
  position : b.θ 0 = z
  initial : b.start = v
  predict : oblique v → ∀ f : Axes b, Prediction g f

theorem Actual.observed (p : Actual g b) (s : Weaver.Cylinder g)
    {z : ℝ} {v : Velocity} (hz : b.θ 0 = z) (hv : b.start = v) : Observed g b z v :=
  ⟨p,s,hz,hv,fun h f => p.forecast f (moving_all b.geodesic.zero 0 _ (hv.symm ▸ h))⟩

end
end Tidal.Letter
