import Tidal.BandFlux.Moment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


/-- All data giving a crossing with small contrast and bounded energy.
The transverse density bound here is independent of any initial box. -/
def shallow (A C N L : ℝ) := {v : Screen | 0 < v 2 ∧ ∃ t > 0,
  let x := flow t (Generic.initial A v)
  x 0 ∈ Ico N (2*N) ∧ x 1 = 0 ∧ x 2 ≠ 0 ∧ Turn.State.h x ≤ C/N ∧ |contrast x| ≤ L}

theorem unit : weight (Ioo (0:ℝ) 1) ≤ 1 := by
  unfold weight
  refine (setLIntegral_mono (measurable_const (a := (1:ℝ≥0∞))) (fun r hr => ?_)).trans ?_
  · simpa using ENNReal.ofReal_le_ofReal hr.2.le
  rw [setLIntegral_one,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]

theorem contrast_bound (A : ℝ) (hc : 0 < C) (hn : 0 < N) (hl : 0 < L) :
    volume (shallow A C N L) ≤ ENNReal.ofReal (16*C^2*L/N) := by
  have hh : 0 < 2*C/N := by positivity
  have h := estimate A hn hh hl (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  rw [show 4*N*(2*C/N)^2*L = 16*C^2*L/N by field_simp; ring] at h
  have ha := mul_meas_ge_le_lintegral (μ := volume)
    (flux A (S := portion N (2*C/N) L (Ioo 0 1)) (measurable_portion measurableSet_Ioo)
      (fun _ hv => hv.2)).1 1
  rw [one_mul] at ha
  apply le_trans _ ((ha.trans h).trans (mul_le_of_le_one_right' unit))
  apply measure_mono
  rintro v ⟨hv,t,ht,ht',hz,hp,hH,hL⟩
  change 1 ≤ count A atZero _ v
  rw [total]
  have hi : 1 ≤ (visits A (portion N (2*C/N) L (Ioo 0 1)) v).encard := by
    apply Set.one_le_encard_iff_nonempty.mpr
    refine ⟨coordinates (flow t (Generic.initial A v)),
      ⟨mem_box.mpr ⟨(good hz hp).2,⟨ht'.1,ht'.2.le⟩,?_,hL⟩,good hz hp⟩,
      hv,t,ht,(recover hz hp).symm⟩
    change |signed _| ≤ _
    rw [magnitude hz hp,mul_div_assoc]
    exact bound hz hH
  simpa using ENat.toENNReal_mono hi

theorem summable_contrast (A : ℝ) (hc : 0 < C) {d : ℕ → ℝ} (hd : ∀ b, 0 < d b)
    (h : Summable d) : ∀ᵐ v ∂volume, ∀ᶠ b : ℕ in atTop,
      v ∉ shallow A C (2^b) (2^b*d b) := by
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (b := ENNReal.ofReal (∑' b, 16*C^2*d b)) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun b => mul_nonneg (by positivity) (hd b).le)
    (h.mul_left _)]
  refine ENNReal.tsum_le_tsum fun b => (contrast_bound A hc (by positivity)
    (mul_pos (by positivity) (hd b))).trans_eq ?_
  congr 1
  field_simp

end
end Tidal.BandFlux
