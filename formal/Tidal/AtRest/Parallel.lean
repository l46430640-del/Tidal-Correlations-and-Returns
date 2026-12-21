import Tidal.AtRest.Orbit
import Tidal.AtRest.Circle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
variable {i : Fin 2} {u : ℝ}
variable (h : Radial s r)
include h

theorem drift (i : Fin 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ x, dist (offset s (curve s r x) i) (orbit s 0 (curve s r x) i T) < ε ∧
      ∀ U ≥ T, dist (orbit s 0 (pull s r U x) i T) (orbit s 0 (pull s r U x) i U) < ε := by
  obtain ⟨C,hC,hb⟩ := connections h i
  have hv := ((Still.vanishes r.o).const_mul 256).const_mul (C/exp r.κ)
  rw [mul_zero,mul_zero] at hv
  filter_upwards [r.time_late.eventually (eventually_gt_atTop 0),r.time_late.eventually
    (Still.late r.o),r.time_late.eventually (hv.eventually_lt_const he),
    eventually_ge_atTop s.A] with T ht hl he' hT x
  constructor
  · rw [dist_comm,Real.dist_eq]
    have hh := bound h (specification h x).1 hC hb ht hl
    rw [h.earlier hT] at hh
    exact hh.trans_lt he'
  intro U hu
  have hU := hT.trans hu
  let q := pull s r U x
  have hz : path s r 0 q (r.time U) 1 = 0 := by
    have hf := (conjugate h hU q).symm
    rw [show evolve s 0 U q = _ from sends h hU x,image] at hf
    exact congrFun hf 1
  have hu' : r.time T ≤ r.time U :=
    (r.order.le_iff_le (r.time_mem T) (r.time_mem U)).mp (by rwa [h.earlier hT,h.earlier hU])
  have hh := controls h hC hb ht hl hu' fun _ hw =>
    Still.finite (h.flight 0 q) (charges r).1 (charges r).2 hz (ht.le.trans hw.1) hw.2
  rw [h.earlier hT,h.earlier hU] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt he'

theorem orbit_continuous (hT : s.A ≤ T) (i : Fin 2) :
    Continuous (fun q => orbit s 0 q i T) := by
  obtain ⟨e,he,_,_⟩ := h.finite_homeo hT
  have hc := (continuous_apply i).comp ((e.continuous.comp
    (show Continuous (fun q : Plane => (((0:Plane),q),(0:Plane))) from
      (continuous_const.prodMk continuous_id).prodMk continuous_const)).snd)
  rw [he] at hc
  simpa only [Function.comp_def,flow,position,Pi.zero_apply,zero_add] using! hc

theorem continuity : Continuous (fun x => offset s (curve s r x)) := by
  apply continuous_pi
  intro i
  have hu : TendstoUniformly (fun T x => orbit s 0 (curve s r x) i T)
      (fun x => offset s (curve s r x) i) atTop :=
    Metric.tendstoUniformly_iff.mpr fun _ he =>
      (drift h i he).mono fun _ ht x => (ht x).1
  exact hu.continuous ((eventually_ge_atTop s.A).mono fun _ ht =>
    (orbit_continuous h ht i).comp (embedding h).continuous).frequently

end
end Tidal.AtRest
