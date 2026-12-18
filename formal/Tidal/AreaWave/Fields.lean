import Tidal.AreaWave.Initial
import Tidal.AreaWave.Primitive

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! Quadratures and conversion of the two logarithms. -/

structure Frame (r : ℝ) (q : Weaver.Data) (v : Sheet) : Prop where
  source : Admissible r q
  solve : Slab (data r q) univ v
  moment : ∀ p, constraint v p = 0

def area (r : ℝ) (p : Point) := r*exp (-p.1)
def length (q : Weaver.Data) (v : Sheet) := primitive q.U (fun p => w v p/2)
def scale (r : ℝ) (q : Weaver.Data) (v : Sheet) (p : Point) :=
  area r p*exp (-2*length q v p)
def shift (r : ℝ) (q : Weaver.Data) (v : Sheet) :=
  primitive q.A (fun p => scale r q v p*u v p)
def lapse (r : ℝ) (v : Sheet) (p : Point) := (a v p/area r p)^2
def potential (r : ℝ) (v : Sheet) (p : Point) := (b v p+2*log (area r p)+log 2)/2
def curl (r : ℝ) (v : Sheet) (p : Point) := -2*d v p*area r p/a v p
def secondForm (r : ℝ) (q : Weaver.Data) (v : Sheet) := primitive q.H (curl r v)
def firstForm (r : ℝ) (q : Weaver.Data) (v : Sheet) :=
  primitive q.G (fun p => -shift r q v p*curl r v p)

variable {r : ℝ} {q : Weaver.Data} {v : Point → Fin 6 → ℝ}
  {p : Point} {x : ℝ}

namespace Frame
variable (g : Frame r q v)
include g

theorem pos (p : Point) : 0 < area r p := mul_pos g.source.radius (exp_pos _)

theorem ready (x : ℝ) : starts r q v x := init_values (g.solve.row0 x)

theorem loop (p : Point) : v (p.1,p.2+1) = v p := g.solve.period (mem_univ p.1) p.2

theorem initial_a (x : ℝ) : a v (0,x) = r*√(q.α x) := by
  rw [a,(g.ready x).1,exp_log (mul_pos g.source.radius (sqrt_pos.2 (g.source.lapse x)))]

theorem field : ContDiff ℝ ∞ v :=
  contDiff_iff_contDiffAt.mpr fun _ => g.solve.smooth (mem_univ _)

theorem sm_length : ContDiff ℝ ∞ (length q v) := by
  have h := g.field
  apply primitive_smooth g.source.U.1
  unfold w
  fun_prop

theorem sm_scale : ContDiff ℝ ∞ (scale r q v) := by
  have h := g.sm_length
  unfold scale area
  fun_prop

theorem sm_shift : ContDiff ℝ ∞ (shift r q v) := by
  have h := g.field
  apply primitive_smooth g.source.A.1
  exact g.sm_scale.mul (by unfold u; fun_prop)

theorem sm_lapse : ContDiff ℝ ∞ (lapse r v) := by
  have h := g.field
  apply ContDiff.pow
  apply ContDiff.div _ _ (fun p => (g.pos p).ne')
  · unfold a l; fun_prop
  unfold area; fun_prop

theorem sm_potential : ContDiff ℝ ∞ (potential r v) := by
  have h := g.field
  have hc : ContDiff ℝ ∞ (fun p => log (area r p)) :=
    ContDiff.log (by unfold area; fun_prop) (fun p => (g.pos p).ne')
  unfold potential b
  fun_prop

theorem sm_curl : ContDiff ℝ ∞ (curl r v) := by
  have h := g.field
  apply ContDiff.div _ _ (fun p => (a_pos v p).ne')
  · unfold d b area; fun_prop
  unfold a l; fun_prop

theorem sm_second : ContDiff ℝ ∞ (secondForm r q v) :=
  primitive_smooth g.source.H.1 g.sm_curl

theorem sm_first : ContDiff ℝ ∞ (firstForm r q v) :=
  primitive_smooth g.source.G.1 (g.sm_shift.neg.mul g.sm_curl)

theorem loop_length (p : Point) : length q v (p.1,p.2+1) = length q v p :=
  primitive_period g.source.U.2 (fun y => by simp only [w,g.loop y]) _

theorem loop_shift (p : Point) : shift r q v (p.1,p.2+1) = shift r q v p :=
  primitive_period g.source.A.2 (fun y => by simp only [scale,area,g.loop_length y,u,g.loop y]) _

theorem loop_lapse (p : Point) : lapse r v (p.1,p.2+1) = lapse r v p := by
  simp only [lapse,a,l,g.loop p,area]

theorem loop_potential (p : Point) : potential r v (p.1,p.2+1) = potential r v p := by
  simp only [potential,b,g.loop p,area]

theorem loop_curl (p : Point) : curl r v (p.1,p.2+1) = curl r v p := by
  simp only [curl,a,l,d,b,g.loop p,area]

theorem loop_second (p : Point) : secondForm r q v (p.1,p.2+1) = secondForm r q v p :=
  primitive_period g.source.H.2 g.loop_curl _

theorem loop_first (p : Point) : firstForm r q v (p.1,p.2+1) = firstForm r q v p :=
  primitive_period g.source.G.2
    (fun y => by rw [g.loop_shift y,g.loop_curl y]) _

omit g in
theorem Tarea : Along p T (area r) (-area r p) := by
  apply (((Along.radius p T).neg.exp).scale r).eq
  unfold area T
  ring

omit g in
theorem Xarea : Along p X (area r) 0 := by
  apply (((Along.radius p X).neg.exp).scale r).eq
  simp

theorem Tlength (p : Point) : Along p T (length q v) (w v p/2) :=
  primitive_T _ ((contDiff_iff_contDiffAt.mpr fun _ =>
    g.solve.sm_w (mem_univ _)).continuous.div_const 2) p

theorem Tscale (p : Point) : Along p T (scale r q v) (-(1+w v p)*scale r q v p) := by
  apply (Tarea.mul (((g.Tlength p).scale (-2)).exp)).eq
  unfold scale
  ring

theorem Tshift (p : Point) : Along p T (shift r q v) (scale r q v p*u v p) :=
  primitive_T _ (g.sm_scale.continuous.mul
    (contDiff_iff_contDiffAt.mpr fun _ => g.solve.sm_u (mem_univ _)).continuous) p

theorem Tsecond (p : Point) : Along p T (secondForm r q v) (curl r v p) :=
  primitive_T _ g.sm_curl.continuous p

theorem Tfirst (p : Point) : Along p T (firstForm r q v) (-shift r q v p*curl r v p) :=
  primitive_T _ (g.sm_shift.neg.mul g.sm_curl).continuous p

end Frame

end
end Tidal.AreaWave
