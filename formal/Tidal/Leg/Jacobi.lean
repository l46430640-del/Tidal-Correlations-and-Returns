import Tidal.Leg.Perturbation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}
variable {v h : α × ℝ → X → State} {k : α × ℝ → X → ℂ} {σ : α → ℂ}

/-- Cancellation of the entire unsuppressed linear part by the two
Jacobi fields. No variation in the other three orbit parameters is needed. -/
theorem phase_rate (T V E a N : ℂ) :
    1 * a + T * (V * N / E) + (1 - T * V) * N / E = a + N / E := by ring

theorem height_rate (T : ℂ) (y u : State) (N : ℂ) :
    K y * phase T u + y .w * (u .w + N / energy y) - y .w * N / energy y =
      speed T y u := by
  unfold speed
  ring

theorem speed_rate (T : ℂ) (y u : State) (N : ℂ) (he : energy y ≠ 0) :
    -2 * y .w * K y * phase T u + K y * (u .w + N / energy y) +
      (K y * u .w + y .w * (y .w * N / energy y)) =
    -2 * K y * height T y u + N := by
  unfold height
  field_simp
  unfold energy
  ring

theorem push (i : Bool) {σ : ℂ} (hs : σ ≠ 0) (T k : ℂ) (y v u h : State) :
    K y + σ^2 * (-2 * K y * height T y u + residual i σ T k y v u h) =
    rhs i T (perturb σ T y u) (perturbX σ T k y v u h) .w := by
  simp only [residual,rhs]
  field_simp
  ring

def idealDerivative (e : X) (y : α × ℝ → X → State) (z : α × ℝ) :=
  Jets.D e (fun x => K (y z x))

def Orbit (B : Band α) (i : Bool) (y v : α × ℝ → X → State) :=
  ∀ j, Time B (fun z x => y z x j) (fun z x => ideal i (y z x) (v z x) j)

omit [NormedSpace ℂ X] in
theorem Orbit.accel (r : Orbit B i y v) :
    Time B (fun z x => K (y z x)) (fun z x => -2 * y z x .w * K (y z x)) := by
  apply ((((r .f).left (-2)).exp.mul ((r .l).neg.exp.pow 2)).mul ((r .m).pow 2)).point
  intro z x
  simp only [ideal,K,main,I,neg_zero,mul_zero,add_zero]
  ring

end
end Tidal.Leg
