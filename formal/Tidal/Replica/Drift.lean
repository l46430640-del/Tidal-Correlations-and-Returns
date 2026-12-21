import Tidal.Replica.Stretch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}

def horizontal (s : Model) (r : Reference) (t x : ℝ) :=
  r.first s*exp r.κ*A₁ r.o r.offset t (r.angle x)-s.G (r.site t x)

def lateral (s : Model) (r : Reference) (t x : ℝ) :=
  r.second s*exp r.κ*A₂ r.o t-s.H (r.site t x)

namespace Copy
variable (h : Copy s r t x)
include h

theorem constant_one : HasDerivAt (fun u => horizontal s r u x) 0 t := by
  have hg : HasDerivAt (fun T => s.G (T,x)) (-s.g.q (r.site t x)*s.spin (r.site t x)) (r.clock t) :=
    hasDerivAt_pi.mp (Marked.derivative s.solution s.A s.K s.b (r.clock t) x) 0
  convert! ((dA₁ h.1 r.offset (r.angle x)).const_mul (r.first s*exp r.κ)).sub
    (hg.comp t (Reference.clock_diff h.1)) using 1
  rw [mul_assoc (-s.g.q _),h.rate]
  linear_combination -(exp r.κ*r.o.φ t)*h.shear

theorem constant_two : HasDerivAt (fun u => lateral s r u x) 0 t := by
  have hh : HasDerivAt (fun T => s.H (T,x)) (s.spin (r.site t x)) (r.clock t) :=
    hasDerivAt_pi.mp (Marked.derivative s.solution s.A s.K s.b (r.clock t) x) 1
  convert! ((dA₂ h.1).const_mul (r.second s*exp r.κ)).sub
    (hh.comp t (Reference.clock_diff h.1)) using 1
  rw [h.rate,sub_self]

end Copy

def Vertical (s : Model) (r : Reference) (a t x : ℝ) :=
  ∀ u ∈ uIcc a t, Copy s r u x

namespace Vertical
variable (h : Vertical s r a t x)
include h

theorem end_copy : Copy s r t x := h t right_mem_uIcc

theorem fixed : horizontal s r a x = horizontal s r t x ∧ lateral s r a x = lateral s r t x := by
  obtain ⟨_,_,hp⟩ := Pulse.mean (t := t) (u := a) (g := fun _ => 0)
    (f := fun u => horizontal s r u x) (fun u hu => (h u (uIcc_comm t a ▸ hu)).constant_one)
  obtain ⟨_,_,hq⟩ := Pulse.mean (t := t) (u := a) (g := fun _ => 0)
    (f := fun u => lateral s r u x) (fun u hu => (h u (uIcc_comm t a ▸ hu)).constant_two)
  rw [mul_zero] at hp hq
  exact ⟨sub_eq_zero.mp hp,sub_eq_zero.mp hq⟩

end Vertical

end
end Tidal.Replica
