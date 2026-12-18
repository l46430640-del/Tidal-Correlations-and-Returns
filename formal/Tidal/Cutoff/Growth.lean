import Tidal.Cutoff.Crests
import Tidal.Cutoff.Passage

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Pulse Tides Tidal.Frame

variable {δ : ℝ}

private theorem gauge_order (C : ℝ) (hd : 0 < δ) :
    ∃ B > 0, ∀ {a : Train} {θ : ℝ → ℝ}, Track a θ C δ →
      ∀ {i : ℕ} {t : ℝ}, t ∈ arc a i →
      |log (gauge (pose a.o t (θ t)))| ≤ B*log (a.T (i-1)) := by
  obtain ⟨B,hB,A,h⟩ := late_gauge C hd
  refine ⟨B+|A|,by positivity,?_⟩
  intro a θ p i t ht
  have hh : 1 ≤ log (a.T (i-1)) := Duration.log_ge_one p.tail (a.starts _)
  by_cases he : A ≤ a.T (i-1)
  · have hg := h ⟨a,i,p.toControlled,t,θ t,ht,((p.full i).speed t ht).1⟩ he
    exact hg.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _)) (zero_le_one.trans hh))
  have ha := (le_of_not_ge he).trans (le_abs_self A)
  linarith only [(p.point ht).small,ha,le_mul_of_one_le_right (abs_nonneg A) hh,
    mul_pos hB (zero_lt_one.trans_le hh),abs_nonneg A]

/-- From a turning point to the following passage the log curvature
overtakes the entire past of either observer by at least T - O(log T).
The constants are uniform in the train, the sweep and both tracks. -/
theorem passage_gain (C : ℝ) (hd : 0 < δ) :
    ∃ K > 0, ∃ A, ∀ {a : Train} {θ η : ℝ → ℝ} {z : ℝ} {j : ℕ → ℕ},
      Timing.Chain a z j C → Track a θ C δ → Track a η C δ →
      ∀ (i : ℕ), A ≤ a.T i → ∀ t ∈ arc a (i+1), passage (body a θ t) →
        a.T i-K*log (a.T i) ≤ depth a.o t-depth a.o (crest a i) ∧
        a.T i-K*log (a.T i) ≤ measure a.o θ t-peak a.o η (crest a i) := by
  obtain ⟨B,hB,h⟩ := gauge_order C hd
  obtain ⟨A,ha⟩ := passagePosition C hd
  let H := |log (24*512^2/δ)+18*log 3|
  have hH : 0 ≤ H := abs_nonneg _
  refine ⟨32+2*(B+H)+|log δ|,by positivity,A,?_⟩
  intro a θ η z j r p q i hi t ht he
  have hx := (a.starts i).trans (top a i).1.1.le
  have hc := controls hx ((begin_succ a i).ge.trans ht.1)
  rw [abs_sub_comm] at hc
  have hp := ha a z j r i hi t ht (θ t) ((p.full _).speed _ ht).1 p.toControlled he
  have hl : 1 ≤ log (a.T i) := Duration.log_ge_one p.tail (a.starts i)
  have hl' := zero_lt_one.trans_le hl
  have hm : |a.o.s t| ≤ (H+18)*log (a.T i) := by
    have hh : log (24*512^2/δ)+18*log 3 ≤ H := le_abs_self _
    linarith only [hp,hh,log_le_sub_one_of_pos hl',le_mul_of_one_le_right hH hl]
  have hf : a.T i-(H+20)*log (a.T i) ≤ depth a.o t-depth a.o (crest a i) := by
    linarith only [crest_height p.late i,hm,(abs_sub_abs_le_abs_sub ..).trans hc]
  have hu : depth a.o t-(B+(H+18)/2)*log (a.T i) ≤ measure a.o θ t := by
    have hg := h p ht
    rw [Nat.add_sub_cancel] at hg
    rw [measure,(log_scale (active ht) (p.point ht).pos).2,log_lapse (active ht)]
    linarith only [(abs_le.mp hg).1,root_bound (a.o.s t) (θ t),hm]
  have hv : peak a.o η (crest a i) ≤ depth a.o (crest a i)+(B+|log δ|)*log (a.T i) := by
    obtain ⟨u,hu,hq,_⟩ := maximum q.cont hx
    obtain ⟨l,hul⟩ := cover (q.launch.le.trans hu.1)
    have hi' := ((arc_slot hul).1.trans hu.2).trans_lt (top a i).1.2
    have hj : l-1 ≤ i := Nat.le_of_lt_succ ((zeroes a).lt_iff_lt.mp hi')
    have hg := h q hul
    have hg' := log_le_log (zero_lt_two.trans_le (p.late.sizes (l-1)).1)
      (a.time_mono.monotone hj)
    have hw : log δ ≤ 2*log (root (a.o.s u) (η u)) := by
      rw [root,log_sqrt (cone_pos ..).le,mul_div_cancel₀ _ two_ne_zero]
      exact log_le_log hd (((q.full _).speed _ hul).1.trans (cone_lower ..))
    rw [peak,hq,measure,(log_scale hu.1 (q.point hul).pos).2,log_lapse hu.1]
    linarith only [(abs_le.mp hg).2,mul_le_mul_of_nonneg_left hg' hB.le,
      deeper hu.1 hu.2,hw,neg_le_abs (log δ),abs_nonneg (log δ),
      le_mul_of_one_le_right (abs_nonneg (log δ)) hl]
  constructor <;> linarith only [hf,hu,hv,hl',mul_pos hB hl',mul_nonneg hH hl'.le,
    mul_nonneg (abs_nonneg (log δ)) hl'.le]

end
end Tidal.Cutoff
