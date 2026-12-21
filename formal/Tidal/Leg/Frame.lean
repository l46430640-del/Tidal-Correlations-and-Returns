import Tidal.Leg.Perturbation
import Tidal.Strip.Taylor

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}
variable {v h : α × ℝ → X → State} {k : α × ℝ → X → ℂ} {σ : α → ℂ}

/-- Uniform controls on an ideal comparison solution and its spatial jet.
Here k is the derivative of the active acceleration. -/
structure Frame (B : Band α) (R : Submodule ℝ X) (σ : α → ℂ)
    (y v : α × ℝ → X → State) (k : α × ℝ → X → ℂ) : Prop where
  weight : Weight B R σ
  state : ∀ j, Mild B R (fun z x => y z x j)
  spatial : ∀ j, Mild B R (fun z x => v z x j)
  deriv : Mild B R k
  length : Mild B R (fun z x => main (y z x))
  invn : Mild B R (fun z x => I (y z x))
  invE : Mild B R (fun z x => (energy (y z x))⁻¹)
  area : Fast B R (fun z _ => LocalWave.area z.2 / σ z.1 ^ 3)
  off : Fast B R (fun z x => inactive z.2 (y z x) / σ z.1 ^ 3)
  twist : Fast B R (fun z x => LocalWave.twist (y z x) / σ z.1 ^ 3)

theorem phase_mild (hu : ∀ j, Mild B R (fun z x => u z x j)) :
    Mild B R (fun z x => phase z.2 (u z x)) :=
  (Mild.time.mul (hu .w)).add (hu .f)

namespace Frame
variable (q : Frame B R σ y v k) (hu : ∀ j, Mild B R (fun z x => u z x j))
  (hh : ∀ j, Mild B R (fun z x => h z x j))
include q

theorem first : Frame B (R.prod (realVec Slot)) σ (fun z x => y z x.1)
    (fun z x => v z x.1) (fun z x => k z x.1) :=
  ⟨q.weight.first,fun j => (q.state j).first,fun j => (q.spatial j).first,
    q.deriv.first,q.length.first,q.invn.first,q.invE.first,q.area.first,q.off.first,q.twist.first⟩

theorem acc : Mild B R (fun z x => K (y z x)) :=
  (q.length.mul (q.invn.pow 2)).mul ((q.state .m).pow 2)

include hu

theorem height_mild : Mild B R (fun z x => height z.2 (y z x) (u z x)) :=
  ((q.state .w).mul (phase_mild hu)).sub (hu .w)

theorem speed_mild : Mild B R (fun z x => speed z.2 (y z x) (u z x)) :=
  (q.acc.mul (phase_mild hu)).add ((q.state .w).mul (hu .w))

theorem fvar : Variation B R σ (fun z x => y z x .f)
    (fun z x => perturb (σ z.1) z.2 (y z x) (u z x) .f)
    (fun z x => height z.2 (y z x) (u z x)) :=
  q.weight.shift (q.state .f) (q.height_mild hu)

theorem wvar : Variation B R σ (fun z x => y z x .w)
    (fun z x => perturb (σ z.1) z.2 (y z x) (u z x) .w)
    (fun z x => speed z.2 (y z x) (u z x)) :=
  q.weight.shift (q.state .w) (q.speed_mild hu)

theorem length_var : Variation B R σ (fun z x => main (y z x))
    (fun z x => main (perturb (σ z.1) z.2 (y z x) (u z x)))
    (fun z x => main (y z x) * (-2 * height z.2 (y z x) (u z x))) :=
  ((q.fvar hu).left (c := -2) (by simp)).exp q.length

theorem invn_var : Variation B R σ (fun z x => I (y z x))
    (fun z x => I (perturb (σ z.1) z.2 (y z x) (u z x))) (fun _ _ => 0) := by
  have he := (q.weight.higher (q.state .l) (hu .l)).neg.exp q.invn
  simpa only [I,perturb,neg_zero,mul_zero] using he

theorem acc_var : Variation B R σ (fun z x => K (y z x))
    (fun z x => K (perturb (σ z.1) z.2 (y z x) (u z x)))
    (fun z x => -2 * K (y z x) * height z.2 (y z x) (u z x)) := by
  have hv := ((q.length_var hu).mul (q.invn_var hu).square).mul
    (q.weight.higher (q.state .m) (hu .m)).square
  refine ⟨q.weight,q.acc,((Mild.const (c := -2) (by simp)).mul q.acc).mul
    (q.height_mild hu),?_⟩
  apply hv.error.point
  intro z x
  unfold K
  simp only [perturb]
  ring

theorem close (j : Slot) : Fast B R
    (fun z x => perturb (σ z.1) z.2 (y z x) (u z x) j - y z x j) := by
  cases j with
  | f => exact (q.fvar hu).change
  | w => exact (q.wvar hu).change
  | m => exact (q.weight.higher (q.state .m) (hu .m)).change
  | l => exact (q.weight.higher (q.state .l) (hu .l)).change
  | _ => simp only [perturb,add_sub_cancel_left]; exact q.weight.fast.mul (hu _)

theorem actual (j : Slot) : Mild B R
    (fun z x => perturb (σ z.1) z.2 (y z x) (u z x) j) :=
  ((q.close hu j).mild.add (q.state j)).point fun _ _ => sub_add_cancel _ _

include hh

theorem heightX_mild : Mild B R
    (fun z x => heightX z.2 (y z x) (v z x) (u z x) (h z x)) :=
  (((q.spatial .w).mul (phase_mild hu)).add ((q.state .w).mul (phase_mild hh))).sub (hh .w)

theorem speedX_mild : Mild B R
    (fun z x => speedX z.2 (k z x) (y z x) (v z x) (u z x) (h z x)) :=
  ((q.deriv.mul (phase_mild hu)).add (q.acc.mul (phase_mild hh))).add
    (((q.spatial .w).mul (hu .w)).add ((q.state .w).mul (hh .w)))

theorem actualX (j : Slot) : Mild B R (fun z x =>
    perturbX (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (h z x) j) := by
  have hw := q.weight.fast.mild
  cases j with
  | f => exact (q.spatial .f).add ((hw.pow 2).mul (q.heightX_mild hu hh))
  | w => exact (q.spatial .w).add ((hw.pow 2).mul (q.speedX_mild hu hh))
  | l => exact (q.spatial .l).add ((hw.pow 3).mul (hh .l))
  | m => exact (q.spatial .m).add ((hw.pow 3).mul (hh .m))
  | _ => exact (q.spatial _).add (hw.mul (hh _))

end Frame

end
end Tidal.Leg
