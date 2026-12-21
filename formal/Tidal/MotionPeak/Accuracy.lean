import Tidal.MotionPeak.Recovery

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

def Accurate (a : Train) (i : ℕ) (t θ β : ℝ) : Prop :=
  let q₀ := Shadow.q a.r i
  let E := exp (-(β*a.T i))
  0 < scalar a.o t θ ∧
  |(pose a.o t θ).h| ≤ E ∧ |decode a.o t θ-q₀| ≤ E ∧
  |scalar a.o t θ-Passage.scalar q₀| ≤ E

/-- Every fixed exponent below one works simultaneously for the
inclination, the invariant quotient and the recovered phase. -/
theorem accuracy (C δ : ℝ) (hb : β < 1) :
    ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → ∀ v,
      Summit w.a w.j C w.t w.θ v → Accurate w.a w.j w.t w.θ β := by
  apply scan_late
  apply ultra
  intro u hu
  have ht := (forward (start_top C δ)).mono_left hu
  let s := Pulse.slow ht
  have e : Epoch s Scan.a Scan.j C := ⟨.of_forall Scan.good,by
    simpa only [one_mul] using! ht.eventually (Selection.log_dominated 2 1),slow_time _⟩
  obtain ⟨x,p⟩ := e.base
  refine all_real fun v => Ultrafilter.eventually_imp.mpr fun hp => ?_
  obtain ⟨hA,hQ,hS⟩ := read e p hp
  have hH := (stationary_angle e p hp).1.error
  filter_upwards [hp,hA,hQ.estimate,hS.estimate,hH.estimate,
    ht.eventually (Selection.log_dominated 2 (4/(1-β))),
    ht.eventually (Selection.log_dominated 5 (256*C/(1-β)))] with w hw ha hq hs hh hk hc
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hb)] at hk hc
  have H : exp (-(Sharp.rate s Scan.a Scan.j Scan.t w/2)) ≤ exp (-(β*w.a.T w.j)) := by
    apply exp_le_exp.mpr
    change -(2*(min (w.a.T w.j) (w.a.o.T w.t)-|w.a.o.s w.t|-log (w.a.T w.j)^2)/2) ≤ _
    unfold current at hk hc
    rcases min_choice (w.a.T w.j) (w.a.o.T w.t) with hl|hl <;> rw [hl]
    · linarith only [hk,hw.close,mul_pos (sub_pos.mpr hb) (zero_lt_two.trans_le
        (w.good.late.sizes w.j).1)]
    linarith only [hk,hc,hw.close,(abs_le.mp hw.area).1]
  refine ⟨ha,?_,hq.trans H,hs.trans H⟩
  simpa only [sub_zero] using! hh.trans H

theorem accurate (ha : Controlled a C) (hb : β < 1) :
    ∀ᶠ i in atTop, ∀ t θ v, Summit a i C t θ v → Accurate a i t θ β := by
  obtain ⟨A,hA⟩ := accuracy C 0 hb
  filter_upwards [(a.diverges.comp (tendsto_sub_atTop_nat 1)).eventually
    (eventually_ge_atTop A)] with i hi t θ v hs
  exact hA ⟨a,i,ha,t,θ,hs.arc,abs_nonneg _⟩ hi v hs

end
end Tidal.MotionPeak
