import Tidal.Strip.Regular

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {ι : Type*} [Fintype ι] {L : α × ℝ → X → ι → ℂ}
  {F : α × ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ}
variable [DecidableEq ι]

/-- Conditions directly on the unscaled equation. All radii are
independent of time. The growth of the diagonal is unrestricted. -/
structure System (B : Band α) (R : Submodule ℝ X) (L : α × ℝ → X → ι → ℂ)
    (F : α × ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ) : Prop where
  diag : ∀ i, Regular B R (fun z x => L z x i)
  sign : ∀ i, ∀ᶠ z in (B.space X).l, 0 ≤ (L z.1 z.2 i).re
  affine : ∀ᶠ z in (B.space (X × (ι → ℂ))).l, LinearJet (F z.1 z.2)
  force : ∀ j, ∀ i, Fast B (R.prod (realVec ι)) (fun z y => F z y (probe j) i)

namespace System
variable (q : System B R L F)
include q

theorem diag_uniform :
    ∀ᶠ z in (B.space X).l, ∀ i,
      RegularAt (B.times z.1.1) R z.1.2 z.2 (fun t x => L (z.1.1,t) x i) ∧
        0 ≤ (L z.1 z.2 i).re :=
  eventually_all.mpr fun i => Filter.Eventually.and (q.diag i) (q.sign i)

theorem force_uniform :
    ∀ᶠ z in (B.space (X × (ι → ℂ))).l, ∀ j, ∀ i,
      RegularAt (B.times z.1.1) (R.prod (realVec ι)) z.1.2 z.2
        (fun t x => F (z.1.1,t) x (probe j) i) :=
  eventually_all.mpr fun j => eventually_all.mpr fun i => (q.force j i).1

theorem small :
    Tiny (B.space (X × (ι → ℂ))) (fun z => z.1.2)
      (fun z j => F z.1 z.2 (probe j)) := by
  have h := B.late.space (X × (ι → ℂ))
  exact Tiny.vector h fun j => Tiny.vector h fun i => (q.force j i).2

theorem coefficients :
    ∃ k c : ℝ, k ≤ 0 ∧ 0 < c ∧ ∀ᶠ i in B.base.l, Coefficients
      (B.times i) (B.base.size k i) R (fun t => L (i,t)) (fun t => F (i,t)) (decay c) := by
  obtain ⟨c,hc,h⟩ := q.small
  obtain ⟨a,ha⟩ := Scale.uniform.mp q.diag_uniform
  obtain ⟨b,hb⟩ := Scale.uniform.mp (q.affine.and (q.force_uniform.and h))
  let k := min 0 (min a b)
  have hka : k ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hkb : k ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨k,c/2,min_le_left _ _,half_pos hc,?_⟩
  filter_upwards [during.mp ha,during.mp hb,B.base.nonneg,
    during.mp (B.late.lower k (half_pos hc))] with i hi hj hn hl
  have hx := Scale.mono hn hka
  have hy := Scale.mono hn hkb
  refine ⟨fun t ht x h => hi t ht x (h.trans_le hx),
    fun t ht z h => (hj t ht z (h.trans_le hy)).1,
    fun t ht z h => (hj t ht z (h.trans_le hy)).2.1, ?_⟩
  intro t ht z hz j
  have hm := (hj t ht z (hz.trans_le hy)).2.2
  have he : Real.exp (-(c/2)*t) ≤ B.base.size k i := hl t ht
  refine (norm_le_pi_norm (fun j => F (i,t) z (probe j)) j).trans (hm.trans ?_)
  change Real.exp (-c*t) ≤ B.base.size k i * Real.exp (-(c/2)*t)
  apply le_trans _ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end System

end
end Tidal.Strip
