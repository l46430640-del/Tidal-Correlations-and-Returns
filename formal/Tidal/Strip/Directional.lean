import Tidal.Strip.Path
import Tidal.Strip.Datum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ} {df dg : α × ℝ → X → ℂ}

omit [NormedSpace ℂ X] in
theorem Time.static (u : α → X → ℂ) : Time B (fun z => u z.1) (fun _ _ => 0) :=
  Filter.Eventually.of_forall fun z =>
    (hasDerivAt_const z.1.2 (u z.1.1 z.2)).hasDerivWithinAt

omit [NormedSpace ℂ X] in
theorem Time.clock : Time (X := X) B (fun z _ => (z.2:ℂ)) (fun _ _ => 1) := by
  filter_upwards with z
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 z.1.2 := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' z.1.2).ofReal_comp
  exact ht.hasDerivWithinAt

theorem Space.constant (u : α × ℝ → ℂ) :
    Space B e (fun z _ => u z) (fun _ _ => 0) :=
  Filter.Eventually.of_forall fun z => (hasDerivAt_const 0 (u z.1)).hasDerivWithinAt

theorem line {u : X → ℂ} {x : X} (hu : DifferentiableAt ℂ u x) (e : X) :
    HasDerivAt (fun t : ℝ => u (x+t • e)) (Jets.D e u x) 0 := by
  let l (r : ℝ) := x + r • e
  have hl : HasDerivAt l e 0 := by
    simpa only [one_smul,l] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have h0 : l 0 = x := by simp [l]
  have hd : HasFDerivAt u (fderiv ℂ u x) (l 0) := h0.symm ▸ hu.hasFDerivAt
  exact (hd.restrictScalars ℝ).comp_hasDerivAt 0 hl

theorem Regular.space (hf : Regular B R f) (e : X) :
    Space B e f (fun z => Jets.D e (f z)) :=
  hf.diff.mono fun _ hi => (line hi e).hasDerivWithinAt

theorem Space.value (hf : Space B e f df) (h : Regular B R f) :
    ∀ᶠ z in (B.space X).l, Jets.D e (f z.1) z.2 = df z.1 z.2 := by
  filter_upwards [hf,h.diff] with z hz hd
  exact (line hd e).unique (hasDerivWithinAt_univ.mp hz)

theorem datum_space {u : α → X → ℂ} (hu : Datum B.base R u) (e : X) :
    Space B e (fun z => u z.1) (fun z => Jets.D e (u z.1)) :=
  (Mild.base (B := B) hu.tame hu.real).1.space e

end
end Tidal.Strip
