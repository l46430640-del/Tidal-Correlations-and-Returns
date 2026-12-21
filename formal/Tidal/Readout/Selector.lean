import Tidal.Readout.Space

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

def choose (U L : ℕ → ℝ) (i : ℕ) :=
  amount U L i - √(amount U L i * unitCost (U i))

def fixed (D : ℝ) (U L : ℕ → ℝ) (i : ℕ) :=
  amount U L i - D*unitCost (U i)

def Uses (D : ℝ) (U L M : ℕ → ℝ) :=
  (∀ᶠ i in atTop, Allows D (M i) (L i) (U i)) ∧
  Tendsto (fun i => M i / amount U L i) atTop (𝓝 1)

theorem calibrated (h : Room U L) (D : ℝ) : Uses D U L (fixed D U L) := by
  refine ⟨.of_forall fun i => ?_,?_⟩
  · unfold fixed amount unitCost Allows
    linarith
  have ht := (h.ratio.const_mul D).const_sub 1
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with i hi
  rw [fixed,sub_div,div_self hi.ne',mul_div_assoc]

theorem adaptive (h : Room U L) (hk : 0 < K) : Uses K U L (choose U L) := by
  constructor
  · filter_upwards [h (K^2) (by positivity),h.top.eventually (eventually_gt_atTop 0)]
      with i hi ht
    have hv := unit_pos (U i)
    have hh := (le_sqrt_of_sq_le (show (K*unitCost (U i))^2 ≤ amount U L i*unitCost (U i) by
      rw [mul_pow,sq (unitCost _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hi hv.le))
    change choose U L i + L i + K*unitCost (U i) ≤ 2*U i
    unfold choose
    unfold amount at *
    linarith only [hh]
  have ht := h.ratio.sqrt.const_sub 1
  rw [sqrt_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with i hi
  rw [choose,sub_div,div_self hi.ne']
  have he : amount U L i * unitCost (U i) = unitCost (U i) / amount U L i * amount U L i ^ 2 := by
    field_simp
  rw [he,sqrt_mul' _ (sq_nonneg _),sqrt_sq hi.le,mul_div_cancel_right₀ _ hi.ne']

end
end Tidal.Readout
