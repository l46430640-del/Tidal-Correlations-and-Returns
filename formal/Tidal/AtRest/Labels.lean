import Tidal.AtRest.Undo

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
open Scattering (Space)
abbrev Label := ℝ × Plane

def final (y : Label) : Space := ((0,Still.target y.1),y.2)
def initial (s : Model) (r : Reference) (y : Label) : Space :=
  ((0,curve s r y.1),y.2-offset s (curve s r y.1))

def finite (s : Model) (r : Reference) (T : ℝ) (y : Label) : Space :=
  ((0,pull s r T y.1),y.2-(fun i => orbit s 0 (pull s r T y.1) i T))

variable (h : Radial s r)
include h

theorem continuous : Continuous (initial s r) :=
  (continuous_const.prodMk ((embedding h).continuous.comp continuous_fst)).prodMk
    (continuous_snd.sub ((continuity h).comp continuous_fst))

theorem inverse_eq (hT : s.A ≤ T) (y : Label) :
    inverse s T (final y) = finite s r T y := by
  obtain ⟨e,he,_,_⟩ := h.finite_homeo hT
  apply e.injective
  rw [he,h.inverse_right hT]
  refine Prod.ext (Prod.ext rfl (sends h hT y.1).symm) ?_
  ext i
  exact (sub_add_cancel (y.2 i) _).symm

theorem uniform_forward :
    TendstoUniformly (fun T y => flow s T (initial s r y)) final atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp (forward h) ε he,drift h 0 he,drift h 1 he]
    with T ht h0 h1 y
  rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
  refine ⟨⟨by change dist (0:Plane) 0 < ε; rwa [dist_self],ht y.1⟩,
    (dist_pi_lt_iff he).mpr ?_⟩
  intro i
  change dist (y.2 i) (y.2 i-offset s (curve s r y.1) i+orbit s 0 (curve s r y.1) i T) < ε
  rw [Real.dist_eq,show y.2 i-(y.2 i-offset s (curve s r y.1) i+orbit s 0 (curve s r y.1) i T)
      = offset s (curve s r y.1) i-orbit s 0 (curve s r y.1) i T by ring]
  have hh : dist (offset s (curve s r y.1) i) (orbit s 0 (curve s r y.1) i T) < ε := by
    fin_cases i
    · exact (h0 y.1).1
    exact (h1 y.1).1
  rwa [Real.dist_eq] at hh

theorem uniform_inverse :
    TendstoUniformly (fun T y => inverse s T (final y)) (initial s r) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp (backward h) ε he,eventually_ge_atTop s.A,
    Metric.tendstoUniformly_iff.mp (undo h 0) ε he,Metric.tendstoUniformly_iff.mp (undo h 1) ε he]
    with T ht hT h0 h1 y
  rw [inverse_eq h hT,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
  refine ⟨⟨by change dist (0:Plane) 0 < ε; rwa [dist_self],ht y.1⟩,?_⟩
  rw [initial,finite,dist_sub_left]
  apply (dist_pi_lt_iff he).mpr
  intro i
  fin_cases i
  · exact h0 _
  exact h1 _

end
end Tidal.AtRest
