import Tidal.Replica.Normal
import Tidal.Zoom.Inject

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

namespace Reference
variable (r : Reference) (s : Model)

def offset := exp r.κ*r.c+2*r.o.h r.o.a
def first := 1/(exp (r.F/2)*r.units s)
def second := exp r.κ*exp (r.F/2)/r.units s
def label (θ : ℝ) := (θ-r.θ)/exp r.κ

theorem first_pos : 0 < r.first s := one_div_pos.mpr (mul_pos (exp_pos _) (r.positive _))
theorem second_pos : 0 < r.second s := div_pos (mul_pos (exp_pos _) (exp_pos _)) (r.positive _)

theorem factor : r.second s*exp r.κ = 1/s.K := by
  have := s.positive
  rw [second,units]
  field_simp

theorem shift : r.second s = exp r.F*exp r.κ*r.first s := by
  have h := r.positive s
  rw [first,second,show exp r.F = exp (r.F/2)*exp (r.F/2) by rw [← exp_add,add_halves]]
  field_simp

@[simp] theorem angle_label (θ : ℝ) : r.angle (r.label θ) = θ := by
  rw [label,angle,mul_div_cancel₀ _ (exp_pos _).ne',add_sub_cancel]

@[simp] theorem label_angle (x : ℝ) : r.label (r.angle x) = x := by
  rw [label,angle,add_sub_cancel_left,mul_div_cancel_left₀ _ (exp_pos _).ne']

end Reference

namespace Copy
variable (h : Copy s r t x)
include h

theorem shear :
    s.g.q (r.site t x)*r.second s = Frame.shear r.o r.offset t (r.angle x)*r.first s := by
  rw [h.2.self_of_nhds.2.2,r.shift,exp_neg,Landing.potential,Frame.shear,Reference.offset]
  field_simp
  ring

theorem rate : s.spin (r.site t x)*r.o.n t = r.second s*exp r.κ*r.o.φ t := by
  have hh : exp (2*s.g.twist (r.site t x)) = s.D (r.site t x)^2 := by
    rw [Model.D,two_mul,exp_add,sq]
  have hn := r.o.npos h.1
  have hk := s.positive
  rw [Model.spin,h.density,hh,h.twist,r.factor,div_pow,sq_sqrt (r.o.φpos h.1).le]
  field_simp

theorem orbit_one :
    s.U (r.site t x)*r.first s*r.units s = Frame.U r.o t (r.angle x) := by
  have := r.positive s
  rw [h.length,Reference.first]
  field_simp

theorem orbit_two :
    s.V (r.site t x)*r.second s*r.units s = Frame.V r.o t (r.angle x) := by
  have := r.positive s
  rw [h.other,Reference.second]
  field_simp

end Copy

end
end Tidal.Replica
