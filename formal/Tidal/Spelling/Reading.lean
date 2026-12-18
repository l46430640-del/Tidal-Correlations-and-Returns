import Tidal.Spelling.Rate
import Tidal.Science.Comparison

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped Classical

/-- The fraction of the first N starts spelling the given word.
Only the bit sequence is used. -/
def frequency (b u : ℕ → Bool) (n N : ℕ) :=
  (∑ j ∈ Finset.range N, if ∀ i : Fin n, b (j+i) = u i then (1:ℝ) else 0)/N

theorem observed {p : Pair} (h : PairLaw p) (u : ℕ → Bool) (n : ℕ) :
    Tendsto (frequency (Letter.bits p.1) u n) atTop (𝓝 (gaussMeasure.real (spell u n))) := by
  let F (w : Fin n → (ℕ × Bool) × (ℕ × Bool)) :=
    if ∀ i : Fin n, (w i).1.2 = u i then (1:ℝ) else 0
  have hf (w) : |F w| ≤ 1 := by unfold F; split <;> norm_num
  have hw := h.windows n _ _ Ranks.all_matched F 1 hf
  have he : (fun q => F (readout (record n) q)) =
      (Prod.fst ⁻¹' spell u n).indicator (fun _ : Pair => (1:ℝ)) := by
    funext q
    unfold F
    by_cases hq : q ∈ Prod.fst ⁻¹' spell u n
    · rw [indicator_of_mem hq,if_pos (show ∀ i : Fin n,
        ((readout (record n) q i).1).2 = u i from fun i => hq _ i.isLt)]
    rw [indicator_of_notMem hq]
    exact if_neg (fun hw => hq (fun i hi => hw ⟨i,hi⟩))
  have hm := Fresh.measurable_spell u n
  have hi : invariant (Prod.fst ⁻¹' spell u n) = gaussMeasure (spell u n) := by
    rw [← Measure.map_apply measurable_fst hm,invariant,Measure.map_fst_prod,measure_univ,one_smul]
  rw [he,integral_indicator (hm.preimage measurable_fst),setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,hi] at hw
  unfold frequency
  simp only [survivors,listed,Ranks.allEntries,Finset.card_range,
    Crossover.range_index,F,record,token,moves,Prod.map] at hw
  exact hw

/-- One count, with overlaps. The most frequent string with k ones
is alternating, starting and ending with one. -/
def sample (b : ℕ → Bool) (k N : ℕ) := frequency b alternating (2*k-1) N

def stationary (k : ℕ) := gaussMeasure.real (spell alternating (2*k-1))

theorem measured {p : Pair} (h : PairLaw p) (k : ℕ) :
    Tendsto (sample (Letter.bits p.1) k) atTop (𝓝 (stationary k)) :=
  observed h _ _

theorem highest (u : ℕ → Bool) (n : ℕ) :
    gaussMeasure.real (spell u n) ≤ stationary (tally u n) := by
  have h := Alternation.optimal u n
  rw [Alternation.stroke_eq] at h
  exact h

theorem comparison (k : ℕ) : stationary k ∈ Icc (peak k/2) (2*peak k) := by
  rw [exact_peak]
  obtain ⟨hl,hu⟩ := gauss (spell alternating (2*k-1))
  exact ⟨by unfold stationary mass; linarith,hu⟩

theorem stationary_pos (k : ℕ) : 0 < stationary k :=
  (half_pos (peak_pos k)).trans_le (comparison k).1

theorem stationary_rate : Tendsto (fun k : ℕ => -log (stationary k)/(k:ℝ)) atTop (𝓝 rate) := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat (log 2)
  have ha := limit.sub ht
  have hb := limit.add ht
  rw [sub_zero] at ha
  rw [add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
  · filter_upwards with k
    have hl := log_le_log (stationary_pos k) (comparison k).2
    rw [log_mul two_ne_zero (peak_pos k).ne'] at hl
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hl]) (Nat.cast_nonneg _)
  filter_upwards with k
  have hu := log_le_log (half_pos (peak_pos k)) (comparison k).1
  rw [log_div (peak_pos k).ne' two_ne_zero] at hu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hu]) (Nat.cast_nonneg _)

def measuredRate (b : ℕ → Bool) (k : ℕ) :=
  -log (limUnder atTop (sample b k))/(k:ℝ)

def Reads (b : ℕ → Bool) :=
  (∀ k, Tendsto (sample b k) atTop (𝓝 (stationary k))) ∧
    Tendsto (measuredRate b) atTop (𝓝 rate) ∧
    ∀ u n, ∃ r ≤ stationary (tally u n), Tendsto (frequency b u n) atTop (𝓝 r)

theorem recover {p : Pair} (h : PairLaw p) : Reads (Letter.bits p.1) := by
  refine ⟨measured h,stationary_rate.congr fun k => ?_,
    fun u n => ⟨_,highest u n,observed h u n⟩⟩
  rw [measuredRate,(measured h k).limUnder_eq]

end
end Tidal.Spelling
