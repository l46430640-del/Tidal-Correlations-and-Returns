import Tidal.Track.End

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

open Bounds Strip Soliton Singular
open LocalWave (fields Match)
variable {α : Type*} {s : Scale α} {δ G : ℝ} {A : α → ℝ} {k m : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {S : Submodule ℝ P} {d : Data α (ℂ × P)}

def slice (d : Data α (ℂ × P)) (A : α → ℝ) (m k : ℕ) :=
  (translate (d.leg A k) (shift d A m)).slice (wall k) (Jets.axis P) (d.time A k)

def target (d : Data α (ℂ × P)) (A : α → ℝ) (m : ℕ) (j : α) (x : ℂ × P) : State
  | .w => d.w j x
  | .f => d.f j x
  | .d => d.d j x + shift d A m j x
  | .l => Complex.log (d.n j x)
  | .m => d.slope 0 j x
  | .s => Jets.D (Jets.axis P) (d.f j) x
  | .p => d.slope 1 j x

omit [FiniteDimensional ℂ P] in

theorem initial_trace (d : Data α (ℂ × P)) (A : α → ℝ) (m : ℕ) :
    slice d A m 0 = target d A m := by
  funext j x slot
  let p := translate (d.leg A 0) (shift d A m)
  have hf : p.incoming (j,A j) = fun z => -d.f j z := funext (d.initial_height A j)
  have hd : p.line false (j,A j) x = d.d j x + shift d A m j x := by
    rw [← d.initial_twist A j x]
    change ((d.leg A 0).d j x + shift d A m j x) + (d.leg A 0).drift false j x *
      (A j:ℂ) = _
    unfold Parameters.line
    ring
  change Leg.change false (A j) (p.edge false false (Jets.axis P) (j,A j) x) slot = _
  cases slot with
  | w => exact neg_neg _
  | f => exact (congrArg Neg.neg (congrFun hf x)).trans (neg_neg _)
  | d => exact hd
  | l => rfl
  | m => exact p.incoming_other false _ _ _
  | s =>
    change -Jets.D (Jets.axis P) (p.incoming (j,A j)) x = Jets.D (Jets.axis P) (d.f j) x
    rw [hf]
    simp [Jets.D,fderiv_fun_neg]
  | p => rfl

namespace Start
variable (q : Start s (plane S) (Jets.axis P) d A m δ G)
include q

omit [FiniteDimensional ℂ P] in
theorem final_trace : slice d A m m =
    fields (reference (d.start A m).adjust (Jets.axis P)) (d.time A m) := by
  unfold slice
  rw [wall_even q.even]
  funext j x slot
  let p := translate (d.leg A m) (shift d A m)
  let b := d.time A m j
  let v := (d.start A m).adjust
  have hf : v.f j = fun z => -p.incoming (j,b) z := rfl
  have ht : v.elapsed (j,b) = 0 := sub_self _
  have hd : p.line false (j,b) x = v.d j x := by
    change ((d.leg A m).d j x + (v.d j x - (d.leg A m).line false (j,b) x)) +
      (d.leg A m).drift false j x * (b:ℂ) = _
    unfold Parameters.line
    ring
  change Leg.change false b (p.edge false false (Jets.axis P) (j,b) x) slot =
    reference v (Jets.axis P) (j,b) x slot
  cases slot with
  | w => exact neg_neg _
  | f =>
    rw [reference,EndData.fLine,ht,mul_zero,add_zero,hf]
    rfl
  | d =>
    rw [reference,EndData.dLine,ht,mul_zero,add_zero]
    exact hd
  | l => rfl
  | m => exact p.incoming_other false _ _ _
  | s =>
    rw [reference,EndData.sLine,ht,mul_zero,add_zero,hf]
    change -Jets.D (Jets.axis P) (p.incoming (j,b)) x = _
    simp [Jets.D,fderiv_fun_neg]
  | p =>
    change (d.leg A m).j j x = 0
    rw [d.active,q.stop]

theorem terminal_match {y : α × ℝ → ℂ × P → State} {Q : α × ℝ → ℂ × P → ℂ}
    (h : Terminal q.central.adjust.margins (Jets.axis P) y Q) :
    Match s (plane S) (d.time A m) (fields y (d.time A m)) (slice d A m m) := by
  rw [q.final_trace]
  intro slot
  have ht := (h.error slot).at_time (a := d.time A m) (.of_forall fun j => le_refl (d.time A m j))
  exact ⟨ht.1,ht.2⟩

end Start

namespace Start
variable (q : Start s (plane S) (Jets.axis P) d A m δ G)
include q

theorem retreat (hk : k < m) {t : α → ℂ × P → State}
    (ht : LocalWave.Valid s (Jets.axis P) t)
    (hm : Match s (plane S) (d.time A (k+1)) t (slice d A m (k+1))) :
    ∃ u, Leg.Passage (q.timing.band hk) (plane S) (Jets.axis P) (wall k) (d.time A (k+1))
      ((translate (d.leg A k) (shift d A m)).profile (wall k) (Jets.axis P)) t u ∧
      Match s (plane S) (d.time A k) (fields u (d.time A k)) (slice d A m k) := by
  have h := q.reflection hk q.shift_data (.of_forall fun j => shift_center d A m j 0)
  apply h.backward (axis_real S) (axis_norm P) (q.rule_at hk _) ht
  unfold slice at hm
  rw [Data.leg,← translate_step,wall] at hm
  exact hm

end Start

end
end Tidal.Track
