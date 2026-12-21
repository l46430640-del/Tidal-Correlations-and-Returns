import Tidal.MotionPeak.Order
import Tidal.Summits.Threshold
import Tidal.Transits.Record

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {β η A : ℝ}
open Tides Sharp

/-- Simultaneous comparison at all labels, allowing the normal to depend
on the sweep and on the observer. -/
theorem normal_tests (ha : Controlled a C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ θ, δ ≤ |sin θ| → ∀ t, Passage.Peak a i t θ →
      let R := Optics.balance (Surge.observation a.o t θ)
      (R < 7/4 ↔ q a.r i < 2) ∧ (R < 7/6 ↔ q a.r i ^ 2 < 2) := by
  apply lift_forall (P := fun _ => ℝ)
  intro u hu f
  refine Ultrafilter.eventually_imp.mpr fun h => ?_
  obtain ⟨j,hj⟩ := h.exists
  let Θ := fun i => if δ ≤ |sin (f i)| then f i else f j
  have he : ∀ᶠ i in atTop, δ ≤ |sin (Θ i)| :=
    .of_forall fun i => by unfold Θ; split <;> assumption
  have hp := ((Passage.uniformly a hd).and he).mono fun i hi => hi.1 _ hi.2
  have hc := (Summits.precise ha hd he hp true).accurate
  filter_upwards [h,hp.filter_mono hu,(Summits.test ha hc).filter_mono hu] with i hi hm hh t ht
  have hθ : Θ i = f i := if_pos hi
  rw [hθ] at hm hh
  rw [(hm.unique ht.arc).mp ((ht.unique ht.arc).mpr rfl)]
  exact ⟨(Summits.thresholds hm).1.trans hh.1,(Summits.thresholds hm).2.trans hh.2.1⟩

theorem close_tests (ha : Controlled a C) :
    ∀ᶠ i in atTop, ∀ r : ℝ, |r-q a.r i| ≤ exp (-(1*a.T i)) →
      (r < 2 ↔ q a.r i < 2) ∧ (r ^ 2 < 2 ↔ q a.r i ^ 2 < 2) := by
  apply lift_forall (P := fun _ => ℝ)
  intro u hu f
  let g := fun i => if |f i-q a.r i| ≤ exp (-(1*a.T i)) then f i else q a.r i
  have hh : Latitude.Accurate a g := by
    refine ⟨1,one_pos,.of_forall fun i => ?_⟩
    dsimp only [g]
    split
    · assumption
    simp [le_of_lt (exp_pos _)]
  filter_upwards [(Summits.test ha hh).filter_mono hu] with i hi h
  have he : g i = f i := if_pos h
  rw [he] at hi
  exact ⟨hi.1,hi.2.1⟩

theorem agree (ha : Controlled a C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ t θ v, Summit a i C t θ v →
      let A := scalar a.o t θ
      (∀ l, δ ≤ |sin l| → ∀ r, Passage.Peak a i r l →
        let R := Optics.balance (Surge.observation a.o r l)
        (A < 3/10 ↔ R < 7/4) ∧ (A < 1/(9*√2) ↔ R < 7/6)) ∧
      ∀ r ∈ arc a i, ∀ l, δ ≤ |sin l| → event (pose a.o r l) →
        ∀ V : Velocity, V.unit →
        let W := Spectral.ratio (Boost.rest (pose a.o r l) (lapse a.o r l) V)
        (A < 3/10 ↔ W < 2) ∧ (A < 1/(9*√2) ↔ W < √2) := by
  obtain ⟨A,hA⟩ := decisions C
  obtain ⟨B,hB⟩ := Sharp.accuracy C hd (le_refl 1) one_lt_two
  filter_upwards [normal_tests ha hd,close_tests ha,(a.diverges.comp
    (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop (max A B))]
    with i hn hc hh t θ v h
  have hu := hA a ha i (max_le_iff.mp hh).1 t θ v h
  refine ⟨fun l hl r hr => ?_,fun r hr l hl he V hv => ?_⟩
  · obtain ⟨hx,hy⟩ := hn l hl r hr
    exact ⟨hu.2.1.trans hx.symm,hu.2.2.1.trans hy.symm⟩
  have hw := hB ⟨a,i,ha,r,l,hr,hl⟩ (max_le_iff.mp hh).2 he V hv
  have hx := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hw
  have hy := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hx
  obtain ⟨h₁,h₂⟩ := hc _ ((le_add_of_nonneg_left (abs_nonneg _)).trans hy)
  have hp := (Spectral.recovery (r := pose a.o r l) (pose_valid (active hr) _)
    (lapse_pos (active hr) l) hv he)
  exact ⟨hu.2.1.trans h₁.symm,hu.2.2.1.trans (h₂.symm.trans
    (Real.lt_sqrt (hp.1.symm ▸ (zero_le_one.trans hp.2.1.le))).symm)⟩

end
end Tidal.MotionPeak
