import Tidal.AtRest.Segment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
def offset (s : Model) (q : Plane) : Plane := fun i => limUnder atTop (orbit s 0 q i)

variable {i : Fin 2} {u : ℝ}
variable (h : Radial s r)
include h

theorem excursion (hr : residual s 0 q = 0)
    (hz : 0 ≤ z) (hC : ∀ t ≥ 0, ∀ x, |current s (r.clock t) x i| ≤ z)
    (ht : 0 < t) (hl : Still.width r.o t ≤ 1) (hu : t ≤ u) :
    |orbit s 0 q i (r.clock t)-orbit s 0 q i (r.clock u)| ≤
      z/exp r.κ*(256*Still.width r.o t) :=
  controls h hz hC ht hl hu fun _ hw =>
    Still.rest (h.flight 0 q) (charges r).1 (charges r).2 (pair h hr) rfl (ht.le.trans hw.1)

theorem settles (hr : residual s 0 q = 0) (i : Fin 2) :
    Tendsto (orbit s 0 q i) atTop (𝓝 (offset s q i)) := by
  obtain ⟨C,hC,hb⟩ := connections h i
  have hc : Cauchy (map (fun t => orbit s 0 q i (r.clock t)) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε he
    have hv := ((Still.vanishes r.o).const_mul 256).const_mul (C/exp r.κ)
    rw [mul_zero,mul_zero] at hv
    obtain ⟨b,hb'⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
      ((Still.late r.o).and (hv.eventually_lt_const he)))
    refine ⟨(fun t => orbit s 0 q i (r.clock t)) '' Ici b,
      image_mem_map (Ici_mem_atTop b),?_⟩
    rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩
    rw [Real.dist_eq]
    rcases le_total t u with htu|hut
    · obtain ⟨ha,hl,hh⟩ := hb' _ ht
      exact (excursion h hr hC hb ha hl htu).trans_lt hh
    rw [abs_sub_comm]
    obtain ⟨ha,hl,hh⟩ := hb' _ hu
    exact (excursion h hr hC hb ha hl hut).trans_lt hh
  obtain ⟨L,hL⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have he := h.tend (p := orbit s 0 q i) hL
  rw [offset,he.limUnder_eq]
  exact he

theorem bound (hr : residual s 0 q = 0)
    (hz : 0 ≤ z) (hC : ∀ t ≥ 0, ∀ x, |current s (r.clock t) x i| ≤ z)
    (ht : 0 < t) (hl : Still.width r.o t ≤ 1) :
    |orbit s 0 q i (r.clock t)-offset s q i| ≤ z/exp r.κ*(256*Still.width r.o t) := by
  apply le_of_tendsto (((settles h hr i).comp r.late).const_sub
    (orbit s 0 q i (r.clock t))).abs
  exact (eventually_ge_atTop t).mono fun _ hu => excursion h hr hz hC ht hl hu

end
end Tidal.AtRest
