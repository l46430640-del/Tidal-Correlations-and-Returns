import Tidal.Liouville.Transport
import Tidal.Liouville.Endpoints

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

open Tidal.Data
variable {o w : Orbit} {C s : ℝ}

theorem uniform_from (h : Tail w C) (a : Mark) (s : ℝ)
    (ha : ∀ p, Arrives w a (fun t => path o a p (t+s)) (endpoint o a p)) :
    Uniform a (State.chart o 0) (endpoint o a) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  have hs := tendsto_atTop_add_const_right atTop (-s) tendsto_id
  filter_upwards [hs.eventually (eventually_ge_atTop (0:ℝ)),
    hs.eventually ((vanishes_budget w).eventually_lt_const he),
    hs.eventually ((drift_zero h a).eventually_lt_const he)] with t ht hu hv p
  have h₁ := ((ha p).angle _ ht).trans_lt hu
  have h₂ := ((ha p).rho _ ht).trans_lt hv
  simp only [id_eq,neg_add_cancel_right] at h₁ h₂
  rw [dist_comm,dist_pi_lt_iff he]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact h₁
  exact h₂

theorem uniform (h : Tail o C) (h0 : o.a = 0) (a : Mark) :
    Uniform a (State.chart o 0) (endpoint o a) :=
  uniform_from h a 0 (fun p => by simpa using arrival h h0 a p)

theorem area_preserving (h : Tail o C) (h0 : o.a = 0) (a : Mark) :
    MeasurePreserving (endpoint o a) volume volume := (uniform h h0 a).preserves_area

end
end Tidal.Liouville
