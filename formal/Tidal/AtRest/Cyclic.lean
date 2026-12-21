import Tidal.AtRest.Normal
import Tidal.Transport.Bounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
open Uniqueness (A_le A A_pos)
variable {i : Fin 2}
variable (h : Radial s r)
include h

theorem connections (i : Fin 2) :
    ∃ C ≥ (0:ℝ), ∀ t ≥ 0, ∀ x, |current s (r.clock t) x i| ≤ C := by
  obtain ⟨B,hB,hb⟩ := Transport.bounded (s.initial.smooth i).continuous (s.initial.loop i)
  have ha := A_pos r.o r.offset
  have hn := r.o.npos le_rfl
  have hs := scale_pos s r
  have hk := s.positive
  refine ⟨B+2*A r.o r.offset*r.o.n r.o.a/scale s r+2*r.o.n r.o.a/s.K,by positivity,?_⟩
  intro t ht x
  obtain ⟨h1,h2⟩ := A_le (h.zero.le.trans ht) r.offset (r.angle x)
  obtain ⟨h3,h4⟩ := h.connection ht x
  have hv := hb x
  fin_cases i
  · change |s.G (r.site t x)| ≤ _
    rw [h3]
    apply (abs_add_le ..).trans
    rw [abs_div,abs_of_pos hs]
    exact (add_le_add hv (div_le_div_of_nonneg_right h1 hs.le)).trans
      (le_add_of_nonneg_right (by positivity))
  change |s.H (r.site t x)| ≤ _
  rw [h4]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_pos hk]
  exact add_le_add (hv.trans (le_add_of_nonneg_right (by positivity)))
    (div_le_div_of_nonneg_right h2 hk.le)

theorem relation (hT : s.A ≤ T) (q : Plane) (i : Fin 2) :
    component s 0 q i T = -current s T (track s 0 q T) i*(vector s 0 q T).b := by
  obtain ⟨hx,hy⟩ := cyclic h hT q
  fin_cases i <;> simp [Transport.component,vector,FreeFall.tangent,FreeFall.direction,hx,hy,current]

theorem angle (ht : 0 < t) (q : Plane) :
    HasDerivAt (fun t => path s r 0 q t 0)
      (exp r.κ*((vector s 0 q (r.clock t)).b*r.o.n t)) t := by
  have hd := (r.angle_diff _).comp t ((h.motion ht.le 0 q).comp t
    (Reference.clock_diff (h.zero.le.trans ht.le)))
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  exact (h.normalized hu.le 0 q).1

theorem cyclic_rate (hC : ∀ t ≥ 0, ∀ x, |current s (r.clock t) x i| ≤ z)
    (ht : 0 < t) (q : Plane) :
    ∃ u v, HasDerivAt (fun t => orbit s 0 q i (r.clock t)) u t ∧
      HasDerivAt (fun t => path s r 0 q t 0) v t ∧ |u| ≤ (z/exp r.κ)*|v| := by
  have hx := h.after ht.le
  refine ⟨_,_,(dorbit hx 0 q i).comp t (Reference.clock_diff (h.zero.le.trans ht.le)),
    angle h ht q,?_⟩
  rw [relation h hx,mul_assoc,abs_mul,abs_neg,abs_mul (exp _),abs_of_pos (exp_pos _),
    ← mul_assoc (z / _),div_mul_cancel₀ _ (exp_pos _).ne']
  exact mul_le_mul_of_nonneg_right (hC _ ht.le _) (abs_nonneg _)

end
end Tidal.AtRest
