import Tidal.Liouville.Launch
import Tidal.Science.Logbook

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open Turn Particle Tidal.Frame Letter
open scoped Classical

variable {A C x l p t : ℝ} {u : Flux.Base} {v : Velocity}

/-- The launch momenta include the initial shear. Choose its additive
constant so that all orbits use the same augmented flow. -/
def seed (u : Flux.Base) (p : ℝ) (v : Velocity) (l : ℝ) : Liouville.Joint.Space :=
  let d := Selection.datum u l
  (![v.x,exp (-(u 0))*v.y+(2*State.h d-u 1*cos p)*v.x],
    d,![p,exp (-(u 0))*√(exp (u 2))*v.b])

theorem datum_cont (u : Flux.Base) : Continuous (Selection.datum u) := by
  apply continuous_pi
  intro i
  simp only [Selection.datum_eq]
  fin_cases i <;> first | exact continuous_const | exact continuous_id

theorem seed_cont (u : Flux.Base) (p : ℝ) (v : Velocity) : Continuous (seed u p v) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_)
    ((datum_cont u).prodMk continuous_const)
  have hh := Selection.cont_h.comp (datum_cont u)
  fin_cases i
  · exact continuous_const
  exact continuous_const.add (((continuous_const.mul hh).sub continuous_const).mul continuous_const)

theorem at_time {b : Logbook A C x} (hl : Selection.Launch b.a (Selection.datum u l))
    (hp : b.θ 0 = p) (hv : b.start = v) (ht : 0 ≤ t) :
    b.θ t = (Liouville.Joint.atTime 0 t (seed u p v l)).2.2 0 := by
  have hs : b.a.o.s 0 = 0 := b.zero
  have ha : b.a.o.T 0 = u 0 := by
    change State.chart b.a.o 0 0 = u 0
    rw [hl.chart_zero]
    rfl
  have hn : b.a.o.h 0 = State.h (Selection.datum u l) := by
    rw [← hl.chart_zero,Flux.chart_h hl.start.le]
  have hφ : b.a.o.φ 0 = exp (u 2) := by
    rw [← exp_log (b.a.o.φpos hl.start.le)]
    change exp (State.chart b.a.o 0 4) = _
    rw [hl.chart_zero]
    rfl
  have hq : b.a.o.p 0 = u 1 := congrFun hl.chart_zero 2
  have hr : b.a.o.R 0 = exp (-(u 0)) := by rw [← b.a.o.area_eq hl.start.le,ha]
  have he := (b.geodesic.flight (2*b.a.o.h 0)).eq ht
  change b.v 0 = v at hv
  have hm : given b.a.o (2*b.a.o.h 0) (b.θ 0) (b.v 0) =
      Liouville.label 0 (seed u p v l).1 := by
    simp [given,mark,second,first,shear,U,V,root,cone,hl.start,hp,hv,hs,hn,hr,hq,
      Liouville.label,seed]
  have h₀ : reduce b.a.o b.θ b.v 0 = (seed u p v l).2.2 := by
    simp [reduce,transverse,base,root,cone,hp,hv,hs,hr,hφ,seed]
  rw [hm,h₀,path,hl.chart_zero] at he
  exact congrFun he 0

end
end Tidal.Bell
