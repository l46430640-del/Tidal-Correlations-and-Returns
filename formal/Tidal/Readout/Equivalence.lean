import Tidal.Readout.Transfer

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

variable (p : Actual g b) (hm : moving b.a.o c (b.θ 0) b.start)
  (ha : a ≠ 0) (h : Measured g b a τ L P)
include p hm ha h

theorem closeness (hr : Room (clock P) L ∨ b.Within L) :
    ∃ D > 0, Close b P D := by
  obtain ⟨K,hk,hK⟩ := models p hm ha
  rcases hr with hr|hr
  · refine ⟨K+|2*log (1-1/2)|,by positivity,?_⟩
    filter_upwards [h,hK,hr.top.eventually (eventually_ge_atTop (log 3)),
      (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1)] with i hh hi hp ht
    obtain ⟨hu,hl,f,hf⟩ := hh
    have hw := Tilt.transfer (hi f _ hu).exact hl hf (le_sub_iff_add_le.mp hp)
    refine hw.clock.trans ?_
    change 1 ≤ log (b.area i) at ht
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg (2*log (1-1/2))),
      neg_le_abs (2*log (1-1/2))]
  refine ⟨K,hk,?_⟩
  filter_upwards [h,hK,hr K hk] with i hh hi hr
  obtain ⟨hu,_,f,hf⟩ := hh
  exact (hi f _ hu _ (hf.trans (exp_le_exp.mpr (le_sub_iff_add_le.mpr hr)))).1.clock

theorem iff_budget : Room (clock P) L ↔ b.Within L := by
  constructor
  · intro hr
    obtain ⟨_,hk,hc⟩ := closeness p hm ha h (.inl hr)
    exact (hc.room hk).mp hr
  intro hr
  obtain ⟨_,hk,hc⟩ := closeness p hm ha h (.inr hr)
  exact (hc.room hk).mpr hr

theorem budget_limit (hr : Room (clock P) L ∨ b.Within L) :
    Tendsto (fun i => amount (clock P) L i/amount b.area L i) atTop (𝓝 1) := by
  obtain ⟨_,hk,hc⟩ := closeness p hm ha h hr
  exact hc.equivalent (hr.elim (hc.room hk).mp id)

end
end Tidal.Readout
