import Tidal.Leg.Frame

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}
variable {v h : α × ℝ → X → State} {k : α × ℝ → X → ℂ} {σ : α → ℂ}

namespace Frame
variable (q : Frame B R σ y v k) (hu : ∀ j, Mild B R (fun z x => u z x j))
  (hh : ∀ j, Mild B R (fun z x => h z x j))

theorem relax (w : Weight B R σ) {f : α × ℝ → X → ℂ}
    (hf : Fast B R (fun z x => f z x / σ z.1 ^ 3)) :
    Fast B R (fun z x => f z x / σ z.1 ^ 2) := by
  apply (hf.mul w.fast.mild).point
  intro z x
  have hn := w.ne z.1
  field_simp

theorem reduce (w : Weight B R σ) {f : α × ℝ → X → ℂ}
    (hf : Fast B R (fun z x => f z x / σ z.1 ^ 3)) :
    Fast B R (fun z x => f z x / σ z.1) := by
  apply (hf.mul (w.fast.mild.pow 2)).point
  intro z x
  have hn := w.ne z.1
  field_simp

theorem wall (i : Bool) : Mild B R (fun _ _ => flag i) :=
  .const (by cases i <;> simp [flag])

include q hu

theorem off_small : Fast B R (fun z x =>
    inactive z.2 (perturb (σ z.1) z.2 (y z x) (u z x)) / σ z.1 ^ 3) := by
  have hc := (Mild.const (c := 2) (by simp)).mul_fast (q.close hu .f)
  apply (q.off.mul hc.exp_mild).point
  intro z x
  unfold inactive
  rw [div_mul_eq_mul_div,← Complex.exp_add]
  congr 2
  ring

theorem twist_small : Fast B R (fun z x =>
    LocalWave.twist (perturb (σ z.1) z.2 (y z x) (u z x)) / σ z.1 ^ 3) := by
  have hc := (Mild.const (c := 2) (by simp)).mul_fast (q.close hu .d)
  apply (q.twist.mul hc.exp_mild).point
  intro z x
  unfold LocalWave.twist
  rw [div_mul_eq_mul_div,← Complex.exp_add]
  congr 2
  ring

theorem transverse_small : Fast B R (fun z x =>
    transverse z.2 (perturb (σ z.1) z.2 (y z x) (u z x)) / σ z.1) := by
  have hn := (q.invn_var hu).mild.pow 2
  have ha := reduce (f := fun z _ => LocalWave.area z.2) q.weight q.area
  have hb := reduce q.weight (q.off_small hu)
  apply (((ha.mul hn).mul ((q.actual hu .s).pow 2)).add
    ((hb.mul hn).mul ((q.actual hu .p).pow 2))).point
  intro z x
  unfold transverse
  ring

theorem ideal_small (i : Bool) : Fast B R (fun z x =>
    (ideal i (perturb (σ z.1) z.2 (y z x) (u z x)) (v z x) .d -
      ideal i (y z x) (v z x) .d) / σ z.1) := by
  have h := (((q.wvar hu).sub (q.weight.constant (wall i))).square.add (q.acc_var hu)).small
  apply (h.neg.div (c := 4) (by simp)).point
  intro z x
  simp only [ideal]
  ring

theorem d_small (i : Bool) : Fast B R (fun z x =>
    du i (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (h z x) .d) := by
  have ht := (reduce q.weight (q.twist_small hu)).sub (q.transverse_small hu)
  apply ((q.ideal_small hu i).add (ht.div (c := 4) (by simp))).point
  intro z x
  simp only [du,rhs,ideal]
  ring

include hh

theorem force_small (i : Bool) : Fast B R (fun z x =>
    force i z.2 (perturb (σ z.1) z.2 (y z x) (u z x))
      (perturbX (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (h z x)) / σ z.1 ^ 2) := by
  have hn := (q.invn_var hu).mild.pow 2
  have ha := relax (f := fun z _ => LocalWave.area z.2) q.weight q.area
  have hb := relax q.weight (q.off_small hu)
  have hc := relax q.weight (q.twist_small hu)
  have hx := (q.actualX hu hh .s).sub ((q.actualX hu hh .l).mul (q.actual hu .s))
  have hw := (q.actual hu .w).sub (wall i)
  apply ((((ha.mul hn).mul hx).sub ((hb.mul hn).mul ((q.actual hu .p).pow 2))).add
    ((hc.mul hw).div (c := 2) (by simp))).point
  intro z x
  unfold force
  ring

theorem p_small (i : Bool) : Fast B R (fun z x =>
    du i (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (h z x) .p) := by
  have hx := q.weight.shift (q.spatial .f) (q.heightX_mild hu hh)
  have hl := q.weight.higher (q.spatial .l) (hh .l)
  have hm := q.weight.higher (q.spatial .m) (hh .m)
  have hg := hm.sub (((hx.left (c := 2) (by simp)).add hl).mul
    (q.weight.higher (q.state .m) (hu .m)))
  exact (((q.length_var hu).mul (q.invn_var hu)).mul hg).small

theorem m_small (i : Bool) : Fast B R (fun z x =>
    du i (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (h z x) .m) := by
  have ha := q.actualX hu hh
  have hx := (ha .p).add ((((Mild.const (c := 2) (by simp)).mul (ha .f)).sub (ha .l)).mul
    (q.actual hu .p))
  apply (((q.off_small hu).mul (q.invn_var hu).mild).mul hx).point
  intro z x
  simp only [du,rhs]
  ring

theorem forcing (i : Bool) (j : Slot) : Fast B R (fun z x =>
    du i (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (h z x) j) := by
  have hn := (q.acc_var hu).error.add (q.force_small hu hh i)
  cases j with
  | f => exact (((Mild.const (c := 1) rfl).sub (Mild.time.mul
      (q.state .w))).mul_fast hn).quot q.invE
  | w => exact ((q.state .w).mul_fast hn).quot q.invE
  | d => exact q.d_small hu i
  | l =>
    apply ((q.twist_small hu).neg.div (c := 2) (by simp)).point
    intro z x
    simp only [du,rhs]
    ring
  | m => exact q.m_small hu hh i
  | s => exact q.weight.fast.mul (q.speedX_mild hu hh)
  | p => exact q.p_small hu hh i

end Frame

end
end Tidal.Leg
