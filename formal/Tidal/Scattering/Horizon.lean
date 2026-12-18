import Tidal.Uniqueness.Canonical

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

variable {o : Orbit} {t l : ℝ} {a : Mark} {p : ℝ → Plane}

theorem travel_angle (h : Terminal o) (hl : Tendsto (horizon o) atTop (𝓝 l))
    (hp : Flight o a p) {y : ℝ} (hy : Tendsto (fun s => p s 0) atTop (𝓝 y))
    (ht : 0 ≤ t) : |p t 0-y| ≤ l-horizon o t := by
  obtain ⟨z,hz,hb⟩ := h.bound hl (f := fun s => p s 0) (K := 1) fun s hs => by
    refine ⟨_,hp.angular hs,?_⟩
    rw [one_mul]
    exact (speed_lt a (back_good (h.zero.le.trans hs)) (p s)).le
  rw [tendsto_nhds_unique hy hz]
  simpa using hb t ht

end
end Tidal.Scattering
