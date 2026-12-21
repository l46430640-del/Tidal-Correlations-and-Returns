import Tidal.Readout.Guard
import Tidal.Readout.ScaleBounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

def Fits (U L M : ℕ → ℝ) :=
  ∀ K > 0, ∀ᶠ i in atTop, Allows K (M i) (L i) (U i)

theorem Fits.covers (hy : Bounded b U) (h : Fits U L M) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ i in atTop, M i + K*log (b.area i)+log 2 ≤ amount U L i := by
  filter_upwards [hy.units,h (2*K+1) (by positivity)] with i hi hu
  have hh : log 2 ≤ unitCost (U i) := log_le_log two_pos (le_max_left ..)
  change M i + L i + (2*K+1)*unitCost (U i) ≤ 2*U i at hu
  rw [amount]
  linarith only [mul_le_mul_of_nonneg_left hi hk.le,hh,hu]

theorem Fits.room (h : Fits U L M) (hm : Watch.Precision M) : Room U L := by
  intro K hk
  filter_upwards [h K hk,hm.top.eventually (eventually_ge_atTop 0)] with i hi ht
  change M i + L i + K*unitCost (U i) ≤ 2*U i at hi
  rw [amount]
  linarith only [ht,hi]

theorem successful_in (p : Actual g b) (hx : Watch.Typical x) (ha : a ≠ 0)
    (hr : Measured g b a τ L P)
    (hm : Watch.Precision M) (hw : b.Within M) (h : Fits (clock P) L M) :
    b.Ahead (phase P) M := by
  obtain ⟨J,hJ,hj⟩ := p.safe_band
  obtain ⟨D,hD,hd⟩ := p.stable_reading
  have hp := log_pos (by norm_num : (1:ℝ)<10)
  let K := J+D+log 10
  have hk : 0 < K := by unfold K; positivity
  have hy := bounded_in p ha hr (h.room hm)
  apply b.of_accurate hx hm
  filter_upwards [hj,hd,hr,hm.top.eventually (eventually_ge_atTop 0),
    hw (2*K) (by positivity),h.covers hy (4*K) (by positivity),
    (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1)]
    with i hj' hd' hi h₀ ht he hl
  obtain ⟨hu,hl',f,hf⟩ := hi
  obtain ⟨h₁,h₂,h₃⟩ := hj' f _ hu
  have h₄ := h₃ a ha
  have hs : special (a • f.weyl g (τ i)) = f.signal g (τ i) := Tides.units ha _
  rw [← hs] at h₁ h₂
  change 1 ≤ log (b.area i) at hl
  let H := K*log (b.area i)
  have hu' : log 10 ≤ H ∧ J*log (b.area i) ≤ H ∧ D*log (b.area i) ≤ H := by
    unfold H K
    refine ⟨?_,?_,?_⟩ <;> linarith only [le_mul_of_one_le_right hp.le hl,hp,
      mul_pos hJ (one_pos.trans_le hl),mul_pos hD (one_pos.trans_le hl)]
  rw [mul_assoc] at ht he
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 3/2))
  have hg : 0 ≤ H := hp.le.trans hu'.1
  refine accuracy hu'.1 h₀ ht h₄ h₁ (h₂.trans (exp_le_exp.mpr hu'.2.1))
    (relative hl' (by positivity) he hf) ?_
  rw [hs]
  intro hσ
  exact (hd' f _ hu _ hσ).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr hu'.2.2) (by positivity))

theorem successful (p : Actual g b) (hx : Watch.Typical x) (hr : Measured g b 1 τ L P)
    (hm : Watch.Precision M) (hw : b.Within M) (h : Fits (clock P) L M) :
    b.Ahead (phase P) M := successful_in p hx one_ne_zero hr hm hw h

end
end Tidal.Readout
