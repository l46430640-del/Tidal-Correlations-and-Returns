import Tidal.MotionPeak.Test
import Tidal.Location.Calibration

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

structure Safe (a : Train) (i : ℕ) (C δ B : ℝ) : Prop where
  control : Controlled a C
  complete : i ≠ 0
  point : ∀ t ∈ arc a i, ∀ θ, δ ≤ |sin θ| → ∀ v d, |v| ≤ 1 → |d| ≤ B → test a i t θ v d C

theorem uniform (C B : ℝ) (hd : 0 < δ) :
    ∃ A : ℝ, ∀ a : Train, Controlled a C → ∀ i ≠ 0, A ≤ a.T (i-1) → Safe a i C δ B := by
  have h : ∀ᶠ w in scans C δ, ∀ v d, |v| ≤ 1 → |d| ≤ B →
      test w.a w.j w.t w.θ v d C := by
    apply ultra
    intro u hu
    have ht := (start_top C δ).mono_left hu
    let s := Pulse.slow ht
    have e : Prior s Scan.a Scan.j C := ⟨.of_forall Scan.good,by
      simpa only [one_mul] using! ht.eventually (Selection.log_dominated 2 1),slow_time _⟩
    obtain ⟨_,m⟩ := (now e).base
    refine all_real fun v => all_real fun d => Ultrafilter.eventually_imp.mpr fun hv =>
      Ultrafilter.eventually_imp.mpr fun hb => ?_
    obtain ⟨_,rv⟩ := of_bound s hv
    obtain ⟨_,rd⟩ := of_bound s hb
    apply classify e m (.of_forall Scan.arc) hd (.of_forall Scan.clear) rv rd
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with w hw
    exact pow_le_pow_left₀ (log_nonneg hw) (log_le_log (zero_lt_one.trans_le hw)
      (w.a.time_mono.monotone (Nat.sub_le _ _))) 2
  obtain ⟨A,hA⟩ := scan_late h
  exact ⟨A,fun a ha i hi hh => ⟨ha,hi,fun t ht θ hs => hA ⟨a,i,ha,t,θ,ht,hs⟩ hh⟩⟩

theorem late (ha : Controlled a C) (B : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in atTop, Safe a i C δ B := by
  obtain ⟨A,hA⟩ := uniform C B hd
  filter_upwards [eventually_gt_atTop 0,
    (a.diverges.comp (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop A)]
      with i hi he using hA a ha i hi.ne' he

end
end Tidal.MotionPeak
