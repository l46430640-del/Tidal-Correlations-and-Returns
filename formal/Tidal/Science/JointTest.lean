import Tidal.Science.Test
import Tidal.Timing.Precision
import Tidal.Recurrence.Instrument

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Coupling the shrinking target law to actual measurements.
Form the residual using the early reading here and the late reading there. -/

open Pencil Calibration
variable {A C A' C' x y a : ℝ} {S : Set ℝ} {w : ℕ → ℝ}
variable (b : Logbook A C x) (c : Logbook A' C' y)

def residuals (i : ℕ) := crosscheck b c i i

theorem synchronized (d : Logbook A' C' x) (hr : Watch.Regular S) (hx : x ∈ S)
    (ha : 0 < a) (hl : a < h) :
    ∀ᶠ i in atTop, |residuals b d i| ≤ Timing.precision a i := by
  filter_upwards [b.chain.precise hr hx ha hl b.early_precision,
    d.chain.precise hr hx ha hl d.late_precision] with i hp he
  have ht := (b.chain.point.iter i).1
  have hq : 1+gaussMap^[i] x ∈ Ioc (1:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hu := Calibration.accuracy (d.E_gt i) (reciprocal hq).1 hp he
  have he' := d.E_gt i
  obtain ⟨hv,hi⟩ := Calibration.recover he'
  have hh := conditioning (b.P_pos i).le (one_pos.trans he') (Ioo_subset_Ioc_self hv) hi
  unfold residuals crosscheck
  linarith only [hu,hh.2,Timing.precision_pos a i]

theorem decimal_test (d : Logbook A' C' x) (hr : Watch.Regular S) (hx : x ∈ S) :
    Tendsto (fun i => residuals b d i/(1/10^(i+1))) atTop (𝓝 0) := by
  have hp := half_pos Entropy.hpos
  refine squeeze_zero_norm' ?_ (Timing.smaller hp)
  filter_upwards [synchronized b d hr hx hp (half_lt_self Entropy.hpos)] with i hi
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < 1/10^(i+1))]
  exact div_le_div_of_nonneg_right hi (by positivity)

private theorem transfer {P E u v δ : ℝ} (hp : 0 ≤ P) (he : 1 < E)
    (hv : v ∈ Ioc (1:ℝ) 4) (hp' : |P+hit u| ≤ δ/10) (he' : |E-era v| ≤ δ/10) :
    |hit u-hit v| ≤ 4*|Calibration.residual P E|+δ ∧
      |Calibration.residual P E| ≤ |hit u-hit v|+δ := by
  obtain ⟨hq,hq'⟩ := Calibration.recover he
  have ht := conditioning hp (one_pos.trans he) (Ioo_subset_Ioc_self hq) hq'
  have hy := Calibration.accuracy (P := -hit v) he hv (by
    rw [neg_add_cancel,abs_zero]
    exact (abs_nonneg _).trans he') he'
  have h₁ := abs_le.mp hp'
  have h₂ := abs_le.mp hy
  have hd := abs_nonneg (P+hit u)
  constructor
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,ht.1,le_abs_self (P-inferred E*E),
      neg_le_abs (P-inferred E*E),hd,hp']
  apply ht.2.trans
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,le_abs_self (hit u-hit v),neg_le_abs (hit u-hit v),hd,hp']

theorem calibrated_test (hp : Recurrence.Typical (x,y)) :
    Recurrence.Detector (x,y) (residuals b c) := by
  apply Recurrence.instrument hp
  filter_upwards [b.early_error,c.late_error] with i hi hj
  have hx := (b.chain.point.iter i).1
  have hy := (c.chain.point.iter i).1
  have hx' : 1+gaussMap^[i] x ∈ Ioc (1:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy' : 1+gaussMap^[i] y ∈ Ioc (1:ℝ) 2 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have ht := slope hx' hy'
  rw [add_sub_add_left_eq_sub] at ht
  rw [← Watch.decimal_radius]
  exact ⟨ht,transfer (b.P_pos i).le (c.E_gt i) (reciprocal hy').1 hi hj⟩

theorem PairData.threshold (p : PairData x y) (ha : 0 ≤ a) :
    (∃ᶠ i : ℕ in atTop, |residuals b c i| ≤ 1/(i+1:ℝ)^a) ↔ a ≤ 1 :=
  (calibrated_test b c p.returns).threshold p.returns ha

theorem PairData.critical (p : PairData x y) (ha : 0 < a) :
    ∃ᶠ i : ℕ in atTop, (i+1:ℝ)*|residuals b c i| < a :=
  (calibrated_test b c p.returns).arbitrarily_close p.returns ha

theorem PairData.schedule (p : PairData x y) (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    (hs : Recurrence.Trial w (x,y)) :
    (∃ᶠ i in atTop, |residuals b c i| ≤ w i) ↔ ¬Summable w :=
  (calibrated_test b c p.returns).law hw hs

theorem PairData.eventual_rejection (p : PairData x y) :
    ∀ᶠ i in atTop, 1/10^(i+1) < |residuals b c i| := by
  filter_upwards [p.returns.separate,(calibrated_test b c p.returns).lower]
    with i hi he using hi.trans_le he

end
end Tidal.Letter
