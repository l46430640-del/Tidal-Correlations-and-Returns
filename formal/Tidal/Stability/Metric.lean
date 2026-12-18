import Tidal.Stability.Vacuum
import Tidal.Stability.Observable
import Tidal.Symmetry.Homothety

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain Tidal.Frame
open scoped Classical ContDiff

/-! The actual coframe and spacetime metric. The world is arbitrary
at each parameter; no uniqueness or continuous dependence theorem
is assumed for the hyperbolic problem. -/

abbrev Sample := Basis (Fin 10)

def component (v : Frame.Vector) (i : Axis) (p : Sample) :=
  valuesAt (exp (-p.1)) p.2 v i

def inner (v w : Frame.Vector) (p : Sample) :=
  Frame.inner (fun i => component v i p) (fun i => component w i p)

variable {g : Weaver.Metric} {u : Flux.Base} {c l r ε : ℝ}

theorem field_pos (g : Weaver.Metric) (p : Point) : 0 < Weaver.plane g p 6 := by
  change 0 < 1 / g.Y (Weaver.radius p)
  exact one_div_pos.mpr (g.Ypos _)

theorem component_eq (s : Weaver.Cylinder g) (v : Frame.Vector) (i : Axis) (p : Point) :
    component v i (data (Weaver.plane g) p) = Vacuum.eval g (Weaver.radius p) v i :=
  congrFun (Vacuum.values_eq s (Weaver.radius_pos p) v) i

theorem same (a b : Vacuum.World u c l r ε) :
    Weaver.plane a.g = Weaver.plane b.g := by
  apply unique Weaver.pos (solve b.regular) (solve a.regular) (A := u 0)
  exact fun x => (a.data x).trans (b.data x).symm

theorem same_metric (a b : Vacuum.World u c l r ε) (p : Weaver.Point) (hp : 0 < p.1) :
    Vacuum.eval a.g p = Vacuum.eval b.g p := by
  have he : Weaver.radius (-log p.1,p.2) = p := by simp [Weaver.radius,exp_log hp]
  funext d i
  rw [← he,← component_eq a.regular,← component_eq b.regular,same a b]

theorem component_smooth (s : Weaver.Cylinder g) (v : Frame.Vector) (i : Axis) (p : Point) :
    ContDiffAt ℝ ∞ (component v i) (data (Weaver.plane g) p) := by
  have hf : (data (Weaver.plane g) p).2 6 ≠ 0 := (field_pos g p).ne'
  have hd : (data (Weaver.plane g) p).2 1 ≠ 0 :=
    (s.positive (Weaver.radius_pos p)).2.1.ne'
  unfold component
  cases i <;> simp only [valuesAt] <;>
    fun_prop (disch := first | exact hf | exact hd | exact (sqrt_pos.mpr (field_pos g p)).ne')

variable (z : ∀ ε, Vacuum.World u c l r ε) (hr : 0 < r)
include hr

theorem coframe (v : Frame.Vector) (i : Axis) :
    Regular (fun ε p => Vacuum.eval (z ε).g (Weaver.radius p) v i) := by
  have h := (curve hr z).observable (F := component v i)
    (fun ε p => component_smooth (z ε).regular v i p)
  simpa only [Function.comp_def,component_eq (z _).regular] using h

theorem metric (v w : Frame.Vector) :
    Regular (fun ε p => let e := Vacuum.eval (z ε).g (Weaver.radius p)
      Frame.inner (e v) (e w)) := by
  have h := (curve hr z).observable (F := inner v w) (by
    intro ε p
    have hc := fun a i => component_smooth (z ε).regular a i p
    unfold inner Frame.inner
    fun_prop)
  simpa only [Function.comp_def,inner,component_eq (z _).regular] using h

end
end Tidal.Stability
