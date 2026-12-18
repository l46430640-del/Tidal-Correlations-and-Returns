import Tidal.Science.Clock

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Timing Duration
variable {A C x g τ ε : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

namespace Logbook
variable (b : Logbook A C x)

def remaining (i : ℕ) := Duration.left b.a.o b.θ b.v (b.w.bit i)

theorem remaining_pos (i : ℕ) : 0 < b.remaining i :=
  ((finishes b.track.tail b.geodesic).2 _ (b.geodesic.zero.ge.trans (b.w.start i))).1

/-- Undo the two logarithms on the positive, unclipped part of the dial. -/
theorem undo (hτ : 0 < τ) (i : ℕ) (hi : 0 < (b.proper τ).era i) :
    b.remaining i = τ*exp (-exp ((b.proper τ).era i)) := by
  let y := log τ + -log (b.remaining i)
  change 0 < log (max 1 y) at hi
  have he : 1 ≤ y := le_of_not_ge fun h => by rw [max_eq_left h,log_one] at hi; exact lt_irrefl _ hi
  change b.remaining i = τ*exp (-exp (log (max 1 y)))
  rw [exp_log (lt_of_lt_of_le one_pos (le_max_left 1 y)),max_eq_right he]
  dsimp only [y]
  rw [neg_add,neg_neg,exp_add,exp_neg,exp_log hτ,exp_log (b.remaining_pos i),
    ← mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul]

end Logbook

theorem exp_law {t K : ℝ} (he : 0 < ε) (hm : 0 < m ε)
    (ht : |t-m ε| ≤ K*log (m ε)) :
    |t/m ε-1| ≤ K*log (m ε)/m ε ∧
    exp t = (1/ε)^(t/m ε) ∧
    1/(ε*(m ε)^K) ≤ exp t ∧ exp t ≤ (m ε)^K/ε := by
  have hi : exp (m ε) = 1/ε := by rw [m,exp_neg,exp_log he,one_div]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← div_self hm.ne',← sub_div,abs_div,abs_of_pos hm]
    exact div_le_div_of_nonneg_right ht hm.le
  · rw [Real.rpow_def_of_pos (one_div_pos.mpr he),← hi,log_exp,mul_div_cancel₀ _ hm.ne']
  · have h := exp_le_exp.mpr (show m ε-K*log (m ε) ≤ t by linarith [(abs_le.mp ht).1])
    rwa [exp_sub,hi,mul_comm K,← Real.rpow_def_of_pos hm,div_div] at h
  · have h := exp_le_exp.mpr (show t ≤ m ε+K*log (m ε) by linarith [(abs_le.mp ht).2])
    rw [exp_add,hi,mul_comm K,← Real.rpow_def_of_pos hm] at h
    simpa only [one_div,div_eq_inv_mul,mul_one] using h

/-- The time left is trapped between two explicit scales, not just
specified up to an unspecified perturbation of the exponent. -/
structure Runout (τ Δ ε K r : ℝ) : Prop where
  exactTime : Δ = τ * exp (-((1/ε)^r))
  accuracy : |r-1| ≤ K*log (m ε)/m ε
  lower : τ*exp (-((m ε)^K/ε)) ≤ Δ
  upper : Δ ≤ τ*exp (-(1/(ε*(m ε)^K)))

theorem exponent_error (K : ℝ) :
    Tendsto (fun ε => K*log (m ε)/m ε) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def,Pi.div_apply,id,mul_div_assoc,mul_zero] using
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp m_top).const_mul K

theorem Law.runout (p : Law x Y D) (A C : ℝ) (hg : 0 < g) (hτ : 0 < τ) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ z ∈ ({x,Y ε} : Set ℝ), ∀ b : Logbook A C z,
      b.start.G ≤ g → let i := gap x (Y ε)
        Runout τ (b.remaining i) ε K (b.clock τ i/m ε) := by
  obtain ⟨K,hK,he⟩ := p.dials A C τ hg
  refine ⟨K,hK,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,
    m_top.eventually (eventually_gt_atTop 0) |>.filter_mono (nhdsWithin_mono 0 p.positive)]
    with ε hh hε hm z hz b hb
  obtain ⟨hi,hl⟩ := hh z hz b hb
  obtain ⟨ha,hu,hs,ht⟩ := exp_law (p.positive hε) hm hl
  dsimp only
  rw [b.exact_time hτ _ hi,b.undo hτ _ hi]
  exact ⟨by rw [hu],ha,mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht)) hτ.le,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hs)) hτ.le⟩

end
end Tidal.Letter
