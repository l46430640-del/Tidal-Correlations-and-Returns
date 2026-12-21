import Tidal.BandFlux.Moment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


def hit (A C N : ℝ) (B : Set ℝ) :=
  {v ∈ layer A C | 2*C ≤ N ∧ (dates A N B v).Nonempty}

theorem small (A N : ℝ) (hc : 1 ≤ C) (hm : MeasurableSet B) :
    volume (hit A C N B) ≤ ENNReal.ofReal (256*C^3*log N^3)*weight B := by
  by_cases hn : 2*C ≤ N
  · have hu := overcount A hc hn hm
    have ha := mul_meas_ge_le_lintegral (μ := volume) (flux A (S := portion N (2*C/N) (16*C*N*log N^3) B) (measurable_portion hm)
      (fun _ hv => hv.2)).1 1
    rw [one_mul] at ha
    refine le_trans (measure_mono ?_) (ha.trans hu)
    intro v hv
    have hh : 1 ≤ (dates A N B v).encard := Set.one_le_encard_iff_nonempty.mpr hv.2.2
    exact (show (1:ℝ≥0∞) ≤ _ by simpa using ENat.toENNReal_mono hh).trans
      (compare hv.1 hc hn)
  simp [hit,hn]

variable {V : ℕ → Set ℝ}

def Light (V : ℕ → Set ℝ) :=
  (∑' b : ℕ, ENNReal.ofReal ((b:ℝ)^3)*weight (V b)) ≠ ⊤

theorem thin (A : ℝ) (hc : 1 ≤ C) (hm : ∀ b, MeasurableSet (V b)) (h : Light V) :
    ∀ᵐ v ∂volume, v ∈ layer A C → ∀ᶠ b : ℕ in atTop,
      dates A (2^b) (V b) v = ∅ := by
  let k := 256*C^3*log 2^3
  have hk : 0 ≤ k := by unfold k; have := one_pos.trans_le hc; have := log_pos (show (1:ℝ) < 2 by norm_num); positivity
  have hs : (∑' b : ℕ, volume (hit A C (2^b) (V b))) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
      (b := ENNReal.ofReal k * ∑' b : ℕ, ENNReal.ofReal ((b:ℝ)^3)*weight (V b))
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b => (small A _ hc (hm b)).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul hk,log_pow]
    unfold k
    ring_nf
  filter_upwards [ae_eventually_notMem hs] with v hv ha
  filter_upwards [hv,(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (2*C))] with b hb hn
  exact not_nonempty_iff_eq_empty.mp fun hh => hb ⟨ha,hn,hh⟩

theorem avoid (A : ℝ) (hm : ∀ b, MeasurableSet (V b)) (h : Light V) :
    ∀ᵐ v ∂volume, 0 < v 2 → ∀ᶠ b : ℕ in atTop,
      dates A (2^b) (V b) v = ∅ := by
  filter_upwards [exhaust A,ae_all_iff.mpr fun c : ℕ => thin A (C := c+1)
    (by simp) hm h] with v hv hh hn
  obtain ⟨c,hc⟩ := eventually_atTop.1 (hv hn)
  exact hh c (by simpa using hc (c+1) (by omega))

end
end Tidal.BandFlux
