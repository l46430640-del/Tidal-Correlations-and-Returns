import Tidal.AtRest.Cyclic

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

theorem estimate (hz : 0 ≤ z) (hC : ∀ t ≥ 0, ∀ x, |current s (r.clock t) x i| ≤ z)
    (ht : 0 < t) (hl : Still.width r.o t ≤ 1) (hu : t ≤ u)
    (hv : ∀ w ∈ Icc t u, |Uniqueness.vertical r.o (path s r 0 q) w| ≤
      4*(r.o.R w/r.o.h w)) :
    |orbit s 0 q i (r.clock t)-orbit s 0 q i (r.clock u)| ≤
      z/exp r.κ*(32*Still.allowance r.o t) - z/exp r.κ*(32*Still.allowance r.o u) := by
  apply Liouville.variation (f := fun t => orbit s 0 q i (r.clock t))
    (g := fun t => z/exp r.κ*(32*Still.allowance r.o t)) hu
  intro w hw
  have hw' := ht.trans_le hw.1
  obtain ⟨v,b,hv',hb,he⟩ := cyclic_rate h hC hw' q
  obtain ⟨v',c,hd,hc,hi⟩ := Still.angular (h.flight 0 q) (charges r).1 (charges r).2 hw'.le
    ((Still.thinner (h.zero.le.trans ht.le) hw.1).trans hl) (hv w hw)
  rw [hb.unique hd] at he
  refine ⟨_,_,hv',hc.const_mul _,he.trans ?_⟩
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem controls (hz : 0 ≤ z) (hC : ∀ t ≥ 0, ∀ x, |current s (r.clock t) x i| ≤ z)
    (ht : 0 < t) (hl : Still.width r.o t ≤ 1) (hu : t ≤ u)
    (hv : ∀ w ∈ Icc t u, |Uniqueness.vertical r.o (path s r 0 q) w| ≤
      4*(r.o.R w/r.o.h w)) :
    |orbit s 0 q i (r.clock t)-orbit s 0 q i (r.clock u)| ≤
      z/exp r.κ*(256*Still.width r.o t) := by
  have hx := h.zero.le.trans ht.le
  have hy := hx.trans hu
  apply (estimate h hz hC ht hl hu hv).trans
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [(Still.bounds hx).2,(Still.bounds hy).1,Still.positive hy]

end
end Tidal.AtRest
