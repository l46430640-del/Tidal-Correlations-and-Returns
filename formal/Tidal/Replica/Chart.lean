import Tidal.Replica.Reference

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

namespace Reference

def push (r : Reference) (q : Point) : Point := r.site q.1 ((q.2-r.θ)/exp r.κ)
def pull (r : Reference) (p : Point) : Point := (r.time p.1,r.angle p.2)

theorem push_pull (h : r.clock r.o.a ≤ p.1) : r.push (r.pull p) = p := by
  simp only [push,pull,site,right h,angle,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (exp_pos _).ne']

theorem pull_push (h : r.o.a ≤ p.1) : r.pull (r.push p) = p := by
  simp only [push,pull,site,left h,angle,mul_div_cancel₀ _ (exp_pos _).ne',add_sub_cancel]

theorem smooth_push (h : r.o.a ≤ p.1) : DifferentiableAt ℝ r.push p :=
  ((clock_diff h).differentiableAt.comp p differentiableAt_fst).prodMk
    (by fun_prop)

theorem continuous_pull (r : Reference) : Continuous r.pull :=
  (r.continuous_time.comp continuous_fst).prodMk (r.continuous.comp continuous_snd)

theorem open_pull (h : r.clock r.o.a < p.1) : r.o.a < (r.pull p).1 := by
  change r.o.a < r.time p.1
  exact (r.order.lt_iff_lt self_mem_Ici (r.time_mem _)).mp (by rw [right h.le]; exact h)

/-- The set of actual area coordinates on which the metric agrees
with the radial model at every point of an open neighborhood. -/
def region (r : Reference) (s : Model) := interior
  {p : Point | r.clock r.o.a < p.1 ∧ Copy s r (r.time p.1) p.2}

theorem in_region (h : p ∈ r.region s) : r.clock r.o.a < p.1 ∧ Copy s r (r.time p.1) p.2 :=
  (show p ∈ {z : Point | r.clock r.o.a < z.1 ∧ Copy s r (r.time z.1) z.2} from
    interior_subset h)

end Reference

end
end Tidal.Replica
