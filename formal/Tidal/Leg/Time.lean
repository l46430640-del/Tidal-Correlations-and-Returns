import Tidal.Leg.Correction
import Tidal.Leg.Jacobi

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}
variable {v h : α × ℝ → X → State} {k : α × ℝ → X → ℂ} {σ : α → ℂ}
variable {η : α → X → State} {b : α → ℝ}

def rebuild (σ : α → ℂ) (y u : α × ℝ → X → State) (z : α × ℝ) (x : X) :=
  perturb (σ z.1) z.2 (y z x) (u z x)

def rebuildX (e : X) (σ : α → ℂ) (k : α × ℝ → X → ℂ)
    (y v u : α × ℝ → X → State) (z : α × ℝ) (x : X) :=
  perturbX (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (jet e u z x)

omit [NormedSpace ℂ X] in
theorem weightedT {f d : α × ℝ → X → ℂ} (w : α → ℂ) (hf : Time B f d) :
    Time B (fun z x => w z.1 * f z x) (fun z x => w z.1 * d z x) :=
  ((Time.static (fun a (_ : X) => w a)).mul hf).point fun _ _ => by rw [zero_mul,zero_add]

namespace Correction
variable (q : Correction B R e i σ k y v u)
  (r : Orbit B i y v) (hen : ∀ᶠ z in (B.space X).l, energy (y z.1 z.2) ≠ 0)
include q

theorem phaseT : Time B (fun z x => phase z.2 (u z x))
    (fun z x => u z x .w + residual i (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x)
      (jet e u z x) / energy (y z x)) :=
  ((Time.clock.mul (q.time .w)).add (q.time .f)).point fun _ _ => phase_rate _ _ _ _ _

include r

theorem heightT : Time B (fun z x => height z.2 (y z x) (u z x))
    (fun z x => speed z.2 (y z x) (u z x)) := by
  apply (((r .w).mul q.phaseT).sub (q.time .w)).point
  intro z x
  exact height_rate z.2 (y z x) (u z x) _

include hen

theorem speedT : Time B (fun z x => speed z.2 (y z x) (u z x))
    (fun z x => -2 * K (y z x) * height z.2 (y z x) (u z x) +
      residual i (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (jet e u z x)) := by
  apply ((r.accel.mul q.phaseT).add ((r .w).mul (q.time .w))).eq
  filter_upwards [hen] with z hz
  exact speed_rate z.1.2 (y z.1 z.2) (u z.1 z.2) _ hz

theorem rebuildT (j : Slot) : Time B (fun z x => rebuild σ y u z x j)
    (fun z x => rhs i z.2 (rebuild σ y u z x) (rebuildX e σ k y v u z x) j) := by
  have hw := q.frame.weight.ne
  cases j with
  | f => exact (r .f).add (weightedT (fun a => σ a ^ 2) (q.heightT r))
  | w =>
    apply ((r .w).add (weightedT (fun a => σ a ^ 2) (q.speedT r hen))).point
    intro z x
    exact push i (hw z.1) z.2 (k z x) (y z x) (v z x) (u z x) (jet e u z x)
  | l | m =>
    apply (Rate.add (r _) (weightedT (fun a => σ a ^ 3) (q.time _))).point
    intro z x
    simp only [ideal,du,zero_add,mul_div_cancel₀ _ (pow_ne_zero 3 (hw z.1))]
    rfl
  | s =>
    apply ((r .s).add (weightedT σ (q.time .s))).point
    intro z x
    simp only [ideal,du,rhs,rebuildX,perturbX,pow_two,mul_assoc]
  | p | d =>
    apply (Rate.add (r _) (weightedT σ (q.time _))).point
    intro z x
    simp only [du,mul_div_cancel₀ _ (hw z.1),add_sub_cancel]
    rfl

end Correction

end
end Tidal.Leg
