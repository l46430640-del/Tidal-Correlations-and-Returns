import Tidal.Uniqueness.Reach
import Tidal.Scattering.Memory

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Uniqueness
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t s : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

open Scattering
variable {d b ε : ℝ}

/-- Fix the potential at the end, with the same mark as the flight. -/
def startGauge (o : Orbit) (a : Mark) := a.c+2*o.h o.a

theorem mark_id (o : Orbit) (a : Mark) :
    mark o (startGauge o a) a.m a.k = a := by
  cases a
  simp [mark,startGauge]

theorem expansion (g : FinalGauge o (startGauge o a)) (hp : Flight o a p) :
    ∃ v, Tendsto (fun t => p t 1) atTop (𝓝 v) ∧ ∀ t ≥ 0,
      |p t 1-v-2*o.n t*(a.k-a.c*a.m)+a.m*g.memory t (p t 0)| ≤
        gain a.m*(o.R t*o.h t) := by
  have hv : Flight o (mark o (startGauge o a) a.m a.k) p := by rwa [mark_id]
  simpa only [offset,startGauge,add_sub_cancel_right] using g.kick hv

theorem kick_at (g : FinalGauge o (startGauge o a)) (hp : Flight o a p)
    (hp' : Tendsto p atTop (𝓝 q)) (ht : 0 ≤ t) :
    |p t 1-q 1-2*o.n t*(a.k-a.c*a.m)+a.m*g.memory t (p t 0)| ≤
      gain a.m*(o.R t*o.h t) := by
  obtain ⟨_,hv,hh⟩ := expansion g hp
  rw [← tendsto_nhds_unique hv (tendsto_pi_nhds.mp hp' 1)]
  exact hh _ ht

namespace Light
variable (h : Light o C)
include h

theorem negligible (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, K*(o.R t*o.h t) ≤ ε*o.n t^2 := by
  have he := (o.h_zero.const_mul (|K| * C^2)).eventually_le_const (by simpa using hε)
  filter_upwards [he,h.square,eventually_ge_atTop o.a] with t ht hr hx
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (o.n t)),
    mul_le_mul_of_nonneg_right hr (mul_nonneg (abs_nonneg K) (o.hpos hx).le),
    mul_le_mul_of_nonneg_right (le_abs_self K) (mul_pos (o.rpos hx) (o.hpos hx)).le]

end Light

end
end Tidal.Uniqueness
