import Tidal.Replica.Reference

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

namespace Copy
variable (h : Copy s r t x)
include h

theorem state : s.g.v (r.site t x) = Meridian.image (Meridian.logSpeed r.o r.κ t) (r.polar t x) :=
  h.2.self_of_nhds.1

theorem height : s.g.f (r.site t x) = -log (cone (r.o.s t) (r.angle x)) + r.F :=
  h.2.self_of_nhds.2.1

theorem speed : AreaWave.a s.g.v (r.site t x) = exp (-r.clock t)/r.o.n t := by
  rw [AreaWave.a,AreaWave.l,h.state]
  exact Meridian.light h.1 r.κ

theorem density : s.g.density (r.site t x) = r.o.n t := by
  have hn := r.o.npos h.1
  have he := (s.g.light (r.site t x)).trans h.speed
  change exp (-r.clock t) / _ = _ at he
  have := s.g.pos (r.site t x)
  field_simp at he
  exact he.symm

theorem twist : s.D (r.site t x) = √(r.o.φ t)/r.o.n t := by
  rw [Model.D,World.twist,AreaWave.b,h.state]
  change exp ((2*(log √(r.o.φ t)-log (r.o.n t))-log 2+log 2)/2) = _
  rw [sub_add_cancel,mul_div_cancel_left₀ _ two_ne_zero,exp_sub,
    exp_log (sqrt_pos.mpr (r.o.φpos h.1)),exp_log (r.o.npos h.1)]

theorem length : s.U (r.site t x) = exp (r.F/2)*Frame.U r.o t (r.angle x) := by
  rw [Model.U,h.height,add_comm,add_div,exp_add,neg_div,exp_neg,Frame.U,root,
    ← exp_log (sqrt_pos.mpr (cone_pos ..)),log_sqrt (cone_pos ..).le,one_div]

theorem area : Model.R (r.site t x) * exp r.κ = r.o.R t := Meridian.area h.1 _

theorem other : s.V (r.site t x) = Frame.V r.o t (r.angle x)/(exp r.κ * exp (r.F/2)) := by
  have hu := s.Upos (r.site t x)
  apply mul_left_cancel₀ hu.ne'
  rw [s.area,h.length,Frame.U,Frame.V,← h.area]
  have := root_pos (r.o.s t) (r.angle x)
  field_simp

theorem lapse : s.N (r.site t x)*r.o.n t*r.units s = r.ell t x := by
  have := s.positive
  have hn := r.o.npos h.1
  rw [Model.N,h.twist,h.other,Reference.units,Reference.ell,Frame.lapse,Frame.V,← h.area]
  field_simp

theorem width : s.Bx (r.site t x)*r.units s = exp r.κ*Frame.base r.o t (r.angle x) := by
  rw [Model.Bx,h.speed,div_div_eq_mul_div,div_mul_eq_mul_div,h.lapse,Reference.ell,
    Frame.lapse,Frame.base]
  rw [← h.area]
  change _ / Model.R (r.site t x) = _
  have he : 0 < Model.R (r.site t x) := exp_pos _
  field_simp


end Copy

end
end Tidal.Replica
