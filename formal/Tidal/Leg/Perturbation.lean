import Tidal.Leg.Equation
import Tidal.Strip.Affine

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}

/-- The two coordinates of the homogeneous Jacobi field are the
variations of speed and of phase at time zero. -/
def phase (T : ℂ) (u : State) := T * u .w + u .f
def height (T : ℂ) (y u : State) := y .w * phase T u - u .w
def speed (T : ℂ) (y u : State) := K y * phase T u + y .w * u .w

def perturb (σ T : ℂ) (y u : State) : State
  | .f => y .f + σ^2 * height T y u
  | .w => y .w + σ^2 * speed T y u
  | .l => y .l + σ^3 * u .l
  | .m => y .m + σ^3 * u .m
  | .d => y .d + σ * u .d
  | .s => y .s + σ * u .s
  | .p => y .p + σ * u .p

def heightX (T : ℂ) (y v u h : State) :=
  v .w * phase T u + y .w * phase T h - h .w

def speedX (T k : ℂ) (y v u h : State) :=
  k * phase T u + K y * phase T h + (v .w * u .w + y .w * h .w)

def perturbX (σ T k : ℂ) (y v u h : State) : State
  | .f => v .f + σ^2 * heightX T y v u h
  | .w => v .w + σ^2 * speedX T k y v u h
  | .l => v .l + σ^3 * h .l
  | .m => v .m + σ^3 * h .m
  | .d => v .d + σ * h .d
  | .s => v .s + σ * h .s
  | .p => v .p + σ * h .p

def residual (i : Bool) (σ T k : ℂ) (y v u h : State) :=
  (K (perturb σ T y u) - K y) / σ^2 - (-2 * K y * height T y u) +
    force i T (perturb σ T y u) (perturbX σ T k y v u h) / σ^2

def du (i : Bool) (σ T k : ℂ) (y v u h : State) : State
  | .w => y .w * residual i σ T k y v u h / energy y
  | .f => (1 - T * y .w) * residual i σ T k y v u h / energy y
  | .l => rhs i T (perturb σ T y u) (perturbX σ T k y v u h) .l / σ^3
  | .m => rhs i T (perturb σ T y u) (perturbX σ T k y v u h) .m / σ^3
  | .s => σ * speedX T k y v u h
  | .p => (rhs i T (perturb σ T y u) (perturbX σ T k y v u h) .p -
            ideal i y v .p) / σ
  | .d => (rhs i T (perturb σ T y u) (perturbX σ T k y v u h) .d -
            ideal i y v .d) / σ

/-- Explicit inverse of the two by two matrix. -/
def offset (σ T : ℂ) (y y' : State) : State
  | .w => (y .w * (y' .w - y .w) - K y * (y' .f - y .f)) / (σ^2 * energy y)
  | .f => ((1 - T * y .w) * (y' .w - y .w) + (y .w + T * K y) * (y' .f - y .f)) /
            (σ^2 * energy y)
  | .l => (y' .l - y .l) / σ^3
  | .m => (y' .m - y .m) / σ^3
  | .d => (y' .d - y .d) / σ
  | .s => (y' .s - y .s) / σ
  | .p => (y' .p - y .p) / σ

theorem align {σ : ℂ} (hs : σ ≠ 0) (T : ℂ) (y y' : State) (he : energy y ≠ 0) :
    perturb σ T y (offset σ T y y') = y' := by
  funext j
  cases j <;> simp only [perturb,height,speed,phase,offset] <;>
    field_simp <;> (try unfold energy) <;> ring

theorem affine (i : Bool) (σ T k : ℂ) (y v u b : State) :
    LinearJet (fun h => du i σ T k y v u (h + b)) := by
  have hc (x : ℂ) : LinearJet (fun _ : State => x) := .const x
  have hh (j : Slot) : LinearJet (fun h : State => (h + b) j) :=
    (LinearJet.proj j).add (hc _)
  have hp : LinearJet (fun h => phase T (h + b)) := ((hh .w).left T).add (hh .f)
  have hf : LinearJet (fun h => heightX T y v u (h + b)) :=
    ((hc _).add (hp.left (y .w))).sub (hh .w)
  have hw : LinearJet (fun h => speedX T k y v u (h + b)) :=
    ((hc _).add (hp.left (K y))).add ((hc _).add ((hh .w).left _))
  have hx (j : Slot) : LinearJet (fun h => perturbX σ T k y v u (h + b) j) := by
    cases j with
    | f => exact (hc _).add (hf.left _)
    | w => exact (hc _).add (hw.left _)
    | _ => exact (hc _).add ((hh _).left _)
  let a := perturb σ T y u
  have hn : LinearJet (fun h => residual i σ T k y v u (h + b)) :=
    (hc _).add ((((((hx .s).sub ((hx .l).right (a .s))).left
      (LocalWave.area T * I a ^ 2)).sub (hc _)).add (hc _)).div _)
  apply LinearJet.vector
  intro j
  cases j with
  | w => exact (hn.left _).div _
  | f => exact (hn.left _).div _
  | s => exact hw.left _
  | p =>
    exact ((((hx .m).sub ((((hx .f).left 2).add (hx .l)).right (a .m))).left
      (main a * I a)).sub (hc _)).div _
  | m => exact (((hx .p).add ((((hx .f).left 2).sub (hx .l)).right
      (a .p))).left (inactive T a * I a)).div _
  | d => simp only [du,rhs,ideal]; exact hc _
  | l => simp only [du,rhs]; exact hc _

end
end Tidal.Leg
