import Tidal.Subsequence.Mean
import Tidal.Fluctuation.Concentration
import Tidal.Deviation.Trial

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

open Fluctuation Trial

/-- Exponential tails around the limiting fraction itself. -/
theorem rate {δ : ℝ} (hd : 0 < δ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, area {p | δ ≤ |share n p-price|} ≤
      ENNReal.ofReal (exp (-c*n)) := by
  obtain ⟨c,hc,h⟩ := exponential (half_pos hd)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,Metric.tendsto_nhds.mp converges _ (half_pos hd)] with n hn he
  rw [Real.dist_eq] at he
  refine (measure_mono ?_).trans (hn _ (sensitive n))
  intro p hp
  change δ ≤ |share n p-price| at hp
  change δ/2 ≤ |share n p-∫ p, share n p ∂invariant|
  rw [normalized]
  linarith only [he,hp,abs_sub_le (share n p) (expected n/n) price]

theorem almost : ∀ᵐ p ∂area, Tendsto (fun n => share n p) atTop (𝓝 price) := by
  have h (j : ℕ) : ∀ᵐ p ∂area, ∀ᶠ n in atTop, |share n p-price| < 1/((j:ℝ)+1) := by
    obtain ⟨c,hc,he⟩ := rate (by positivity : 0 < 1/((j:ℝ)+1))
    filter_upwards [bc (exp_summable hc) he] with p hp
    exact hp.mono fun _ hn => lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr h] with p hp
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd).exists
  filter_upwards [hp j] with n hn
  rw [Real.dist_eq]
  exact hn.trans hj

theorem typical : Tendsto (fun u : Trial => share u.N u.p) reliable (𝓝 price) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨c,hc,he⟩ := rate hd
  refine ⟨1,one_pos,c,hc,?_⟩
  filter_upwards [he] with n hn
  refine ⟨_,hn,?_⟩
  rintro u rfl _ hu
  rw [Real.dist_eq]
  exact lt_of_not_ge hu

end
end Tidal.Subsequence
