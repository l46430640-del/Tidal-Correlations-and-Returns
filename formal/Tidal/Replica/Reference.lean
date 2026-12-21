import Tidal.Geometry.Observation
import Tidal.Insertion.Dilation
import Tidal.Causal.Radius
import Tidal.Vacuum.Match

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat

/-- Units and phase of the radial model. F shifts log Y, c fixes the
additive part of Q. These constants do not enter the rate equations. -/
structure Reference where
  o : Turn.Orbit
  κ : ℝ
  θ : ℝ
  F : ℝ
  c : ℝ

namespace Reference
variable (r : Reference)

def angle (x : ℝ) := r.θ + exp r.κ*x
def clock := Landing.clock r.o r.κ
def site (t x : ℝ) : Point := (r.clock t,x)
def polar (t x : ℝ) := pose r.o t (r.angle x)
def ell (t x : ℝ) := lapse r.o t (r.angle x)
def units (s : Model) := s.K * exp r.κ ^ 2 * exp (r.F/2)

theorem positive (s : Model) : 0 < r.units s :=
  mul_pos (mul_pos s.positive (pow_pos (exp_pos _) _)) (exp_pos _)

theorem late : Tendsto r.clock atTop atTop := tendsto_atTop_add_const_right _ r.κ r.o.T_atTop

theorem angle_diff (x : ℝ) : HasDerivAt r.angle (exp r.κ) x := Collar.angle_deriv ..

theorem angle_order : StrictMono r.angle :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (exp_pos _)) _

theorem continuous : Continuous r.angle := continuous_iff_continuousAt.mpr
  fun x => (r.angle_diff x).continuousAt

variable {r} {t : ℝ}

theorem clock_diff (h : r.o.a ≤ t) : HasDerivAt r.clock (r.o.n t) t :=
  (r.o.dT h).add_const _

theorem order (r : Reference) : StrictMonoOn r.clock (Ici r.o.a) :=
  fun _ ha _ hb h => add_lt_add_left (r.o.T_strict ha hb h) _

def time (r : Reference) (T : ℝ) := Causal.parameter r.o (T-r.κ)

theorem time_mem (r : Reference) (T : ℝ) : r.o.a ≤ r.time T := Causal.parameter_mem ..

theorem right {T : ℝ} (h : r.clock r.o.a ≤ T) : r.clock (r.time T) = T := by
  rw [clock,Landing.clock,time,Causal.parameter_eq (le_sub_iff_add_le.mpr h),sub_add_cancel]

theorem left (h : r.o.a ≤ t) : r.time (r.clock t) = t :=
  r.order.injOn (r.time_mem _) h (right (r.order.monotoneOn self_mem_Ici h h))

theorem continuous_time (r : Reference) : Continuous r.time :=
  (Causal.parameter_cont r.o).comp (continuous_id.sub continuous_const)

theorem time_late (r : Reference) : Tendsto r.time atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (r.clock (max r.o.a b))] with T hT
  have ha : r.o.a ≤ max r.o.a b := le_max_left _ _
  exact (le_max_right _ _).trans ((r.order.le_iff_le ha (r.time_mem T)).mp (by
    rw [right ((r.order.monotoneOn self_mem_Ici ha ha).trans hT)]; exact hT))

end Reference

variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

/-- A single angular germ on a fixed slice. No prior agreement of the
two connection potentials or of any time derivatives is required. -/
def Copy (s : Model) (r : Reference) (t x : ℝ) :=
  r.o.a ≤ t ∧ ∀ᶠ y in 𝓝 x, s.g.v (r.site t y) = Meridian.arc r.o r.κ r.θ t y ∧
    s.g.f (r.site t y) = -log (cone (r.o.s t) (r.angle y))+r.F ∧
    s.g.q (r.site t y) = exp (-r.F)*Landing.potential r.o (exp r.κ) r.c t (r.angle y)

def Represents (r : Reference) (G : World) :=
  ∃ L W, Reduced.Radial r.o r.κ r.c r.θ L W ∧ G = Insertion.act r.F W

theorem Represents.copy (h : Represents r G) (ht : r.o.a ≤ t)
    (he : (G.record (r.clock t)).Germ (s.g.record (r.clock t)) x) : Copy s r t x := by
  obtain ⟨L,W,hw,rfl⟩ := h
  have hv : Evolve.row W.v (r.clock t) = Meridian.arc r.o r.κ r.θ t :=
    (hw.through ht).start.trans (Moor.radial ht _ _ _)
  refine ⟨ht,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  obtain ⟨h₁,h₂,h₃⟩ := (Reduced.join_eq ..).mp
    (Reduced.agree s.solution (Insertion.law hw.toSolution r.F) (Collar.Piece.Germ.symm hy))
  exact ⟨h₁.trans (congrFun hv y),h₂.trans (congrArg (· + r.F)
    (congrFun (hw.through ht).initial_f y)),h₃.trans (congrArg (exp (-r.F)*·)
    (congrFun (hw.through ht).initial_q y))⟩

theorem Copy.near (h : Copy s r t x) : ∀ᶠ y in 𝓝 x, Copy s r t y :=
  (eventually_eventually_nhds.mpr h.2).mono fun _ hy => ⟨h.1,hy⟩

end
end Tidal.Replica
