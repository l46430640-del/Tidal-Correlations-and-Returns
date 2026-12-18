import Tidal.Pattern.Staircase
import Tidal.Fresh.Profile

open Set Filter Topology Real
namespace Tidal.Pattern
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits Logbook Marginal)
open Echo (splitAt)
open Watch (time)
open Streak (Sign side)

open Fresh (endOf)

variable {D H : Set ℝ} {L b : ℝ → ℕ} {k n : ℕ}
  {u v : ℕ → Bool} {r s : ℕ → ℕ} {V : ℝ → ℕ → Bool} {T : ℝ → ℕ → ℕ}

theorem min_eq {P : ℕ → Prop} (h : First P n) : sInf {i | P i} = n := by
  exact le_antisymm (Nat.sInf_le h.1) (le_of_not_gt fun hi =>
    h.2 _ hi (Nat.sInf_mem ⟨n,h.1⟩))

theorem miss_prefix {j : ℕ} (hj : 0 < j) (hk : j ≤ k)
    (hu : ∀ i < k, u (n+i) = true)
    (hv : Spelling u v r s n (fun i : Fin k => decide (j ≤ i.val))) :
    Letter.Scan.initial u v = n ∧ Echo.firstLength r s = n ∧
      Letter.Scan.fraction (endOf u n) (endOf v n) k = (j:ℝ)/k := by
  have he (i : ℕ) (hi : i < k) : u (n+i) ≠ v (n+i) ↔ i < j := by
    have hw := hv.block ⟨i,hi⟩
    simp only at hw
    simp [hu _ hi,hw]
  refine ⟨min_eq ⟨by simpa using (he 0 (hj.trans_le hk)).mpr hj,
    fun i hi => not_not.mpr (hv.before _ hi)⟩,min_eq hv.first,?_⟩
  rw [Letter.Scan.fraction,Finset.sum_boole]
  have hb : {i ∈ Finset.range k | endOf u n i ≠ endOf v n i} = Finset.range j := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    exact ⟨fun h => (he _ h.1).mp h.2,fun h =>
      ⟨h.trans_le hk,(he _ (h.trans_le hk)).mpr h⟩⟩
  rw [hb,Finset.card_range]

/-- Every nonzero point of the k-grid occurs at exactly the prescribed
width, with both first disagreements at the same index. -/
theorem Staircase.grid (h : Staircase D u r V T L b) (hk : 0 < k) :
    ∃ n ≥ k, ∀ j ∈ Icc 1 k,
      ∃ ε ∈ D, 0 < ε ∧ b ε = k ∧ Letter.Scan.initial u (V ε) = n ∧ Echo.firstLength r (T ε) = n ∧
        Letter.Scan.fraction (endOf u n) (endOf (V ε) n) k = (j:ℝ)/k := by
  obtain ⟨n,hn,hu,hv⟩ := h.words k hk
  refine ⟨n,hn,fun j hj => ?_⟩
  obtain ⟨ε,hε,he,hb,hs⟩ := hv (fun i => decide (j ≤ i.val))
  exact ⟨ε,hε,he,hb,miss_prefix hj.1 hj.2 hu hs⟩

/-- At the common split the set of limiting fractions is the entire unit
interval. Only positive amplitudes in D are used. -/
theorem Staircase.limits (h : Staircase D u r V T L b) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ᶠ ε in 𝓝[D] 0, 0 < ε ∧ ∃ n,
      Letter.Scan.initial u (V ε) = n ∧ Echo.firstLength r (T ε) = n ∧
        |Letter.Scan.fraction (endOf u n) (endOf (V ε) n) (b ε) - x| < ρ := by
  intro hc
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hc
  obtain ⟨k,hk,hh⟩ := ((h.small δ hδ).and
    ((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).eventually_lt_const hρ
      |>.and (eventually_ge_atTop 1))).exists
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hh.2
  let j := max 1 ⌊x*k⌋₊
  have hj : j ∈ Icc 1 k := ⟨le_max_left ..,max_le hh.2
    ((Nat.floor_mono (mul_le_of_le_one_left hp.le hx.2)).trans (Nat.floor_natCast _).le)⟩
  obtain ⟨n,_,hg⟩ := h.grid hh.2
  obtain ⟨ε,hε,he,hb,hi,ht,hf⟩ := hg j hj
  refine hδ' ⟨?_,hε⟩ ⟨he,n,hi,ht,?_⟩
  · simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos he] using hk ε he hb
  rw [hb,hf,div_sub' hp.ne',mul_comm (k:ℝ) x,abs_div,abs_of_pos hp]
  apply lt_of_le_of_lt _ hh.1
  apply div_le_div_of_nonneg_right _ hp.le
  have hn := mul_nonneg hx.1 hp.le
  have hl : (⌊x*k⌋₊:ℝ) ≤ j := Nat.cast_le.mpr (le_max_right ..)
  have hu : (j:ℝ) ≤ x*k+1 := by
    rw [show j = max 1 ⌊x*k⌋₊ from rfl,Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) (by linarith [Nat.floor_le hn])
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (x*k)],by linarith⟩

theorem Staircase.failure (h : Staircase D u r V T L b) :
    ∃ᶠ ε in 𝓝[D] 0, 0 < ε ∧ ∀ (a : ℕ) (η : ℝ),
      ¬ Fresh.Transition u (V ε) (Letter.Scan.initial u (V ε))
        (Echo.firstLength r (T ε)) a (b ε) η (1/4) := by
  refine (h.limits (right_mem_Icc.mpr zero_le_one)
    (show (0:ℝ) < 1/4 by norm_num)).mono ?_
  rintro ε ⟨he,n,_,hn,hh⟩
  refine ⟨he,fun a η ha => ?_⟩
  rw [hn] at ha
  have ht := (ha.length _ le_rfl).raw
  simp [Fresh.high,Fresh.width] at ht
  linarith only [(abs_lt.mp hh).1,(abs_le.mp ht).2]

end
end Tidal.Pattern
