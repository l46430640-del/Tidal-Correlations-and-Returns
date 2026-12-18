import Tidal.Sampling.Noise

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory
open scoped Classical ENNReal

/-! Mark every k-th count with a new symbol, m times. The first
min(m*k,N) starting positions can now be identified on either side.
This works for any two input records. -/

variable {N k m i j : ℕ}

def slots (k m : ℕ) := (Finset.range m).image fun a => (a+1)*k-1

def tagged (n k m : ℕ) (r : ℕ → ℕ) (i : ℕ) :=
  let B := (Finset.range n).sup r
  if i ∈ slots k m then B+i+1 else min (r i) B

def label (k m i : ℕ) := if i < m*k then i+1 else 0

theorem tags (N k m : ℕ) (r : ℕ → ℕ) :
    Errors N k m r (tagged (N+k-1) k m r) := by
  refine le_trans (b := (slots k m).card) (Finset.card_le_card ?_) ?_
  · intro i hi
    obtain ⟨hi,he⟩ := mem_changes.mp hi
    by_contra h
    exact he (by simp only [tagged,if_neg h,
      min_eq_left (Finset.le_sup (f := r) (Finset.mem_range.mpr hi))])
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem offset (hk : 0 < k) (hi : i < m*k) : ∃ d : Fin k, i+d.val ∈ slots k m := by
  have hh := (Nat.div_lt_iff_lt_mul hk).mpr hi
  have hl := Nat.div_mul_le_self i k
  have hu : i < (i/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (i/k))
  refine ⟨⟨(i/k+1)*k-1-i,?_⟩,Finset.mem_image.mpr
    ⟨i/k,Finset.mem_range.mpr hh,?_⟩⟩
  · simp only [Nat.add_mul,Nat.one_mul]
    omega
  dsimp
  omega

theorem distinct_tag (n : ℕ) (r : ℕ → ℕ) (hi : i ∈ slots k m)
    (he : tagged n k m r i = tagged n k m r j) : i = j := by
  simp only [tagged,if_pos hi] at he
  split at he <;> omega

theorem tagged_label (n : ℕ) (hk : 0 < k) (r : ℕ → ℕ)
    (i j : ℕ) (he : block k (tagged n k m r) i = block k (tagged n k m r) j) :
    label k m i = label k m j := by
  by_cases hi : i < m*k
  · obtain ⟨d,hd⟩ := offset hk hi
    rw [Nat.add_right_cancel (distinct_tag n r hd (congrFun he d))]
  by_cases hj : j < m*k
  · obtain ⟨d,hd⟩ := offset hk hj
    rw [Nat.add_right_cancel (distinct_tag n r hd (congrFun he.symm d))]
  simp only [label,if_neg hi,if_neg hj]

theorem label_entropy (N k m : ℕ) :
    (min (m*k) N:ℕ) * log N / N ≤ empirical N (label k m) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let l := min (m*k) N
  have hs : Finset.range l ⊆ Finset.range N := Finset.range_mono (min_le_right ..)
  have ht : (↑l:ℝ)*log N = ∑ i ∈ Finset.range l, surprise N (label k m) i := by
    have he : (↑l:ℝ)*log N = ∑ _i ∈ Finset.range l, log N := by simp
    rw [he]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ha : i < m*k := (Finset.mem_range.mp hi).trans_le (min_le_left ..)
    have he (j : ℕ) : hit (label k m j) (label k m i) = if j = i then 1 else 0 := by
      simp [label,ha,hit]
      split <;> simp
      omega
    rw [surprise,visits]
    simp_rw [he]
    simp [hs hi]
  rw [ht,total]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ hi _ =>
    (surprise_mem (Finset.mem_range.mp hi) _).1

theorem false_signal (N m : ℕ) (hk : 0 < k) (r s : ℕ → ℕ) :
    ∃ r' s', Errors N k m r r' ∧ Errors N k m s s' ∧
      (min (m*k) N:ℕ) * log N / N ≤ information N (block k r') (block k s') := by
  refine ⟨_,_,tags N k m r,tags N k m s,(label_entropy N k m).trans ?_⟩
  rw [← self_info]
  exact process _ (tagged_label _ hk r) (tagged_label _ hk s)

/-- Even in the range in which an unperturbed estimate on independent
inputs is asymptotically zero, substitutions can force a large answer. -/
theorem bias {N m k : ℕ} (hk : 0 < k) (hl : 2*(k:ℝ)*h ≤ log N) (r s : ℕ → ℕ) :
    ∃ r' s', Errors N k m r r' ∧ Errors N k m s s' ∧
      min 2 (m * log N / N / h) ≤ measured r' s' N k := by
  obtain ⟨r',s',hr,hs,he⟩ := false_signal N m hk r s
  have hp := hpos
  have hn : 0 < (N:ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl|hn
    · simp at hl
      nlinarith [show 0 < (k:ℝ)*h by positivity]
    positivity
  have hu : k*h ≤ log N := by nlinarith only [hl,mul_pos (Nat.cast_pos.mpr hk) hp]
  refine ⟨r',s',hr,hs,?_⟩
  rw [measured,reach,min_eq_left hu]
  apply le_trans _ (div_le_div_of_nonneg_right he (by positivity))
  rcases le_total (m*k) N with hh|hh
  · rw [min_eq_left hh,Nat.cast_mul]
    exact (min_le_right ..).trans_eq (by field_simp)
  rw [min_eq_right hh,mul_div_cancel_left₀ _ hn.ne']
  exact (min_le_left ..).trans ((le_div_iff₀ (by positivity)).mpr (by linarith))

def Sparse (b : ℕ → ℕ) :=
  Tendsto (fun n : ℕ => b n * log n / n) atTop (𝓝 0)

theorem Sparse.small {b : ℕ → ℕ} (hb : Sparse b) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 8 * b N * (log N+1) / N < δ := by
  have hs := (tendsto_order.mp hb).2 (δ/16) (by positivity)
  filter_upwards [hs,log_large.eventually (eventually_ge_atTop 1)] with N hN hl
  have he := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show log N+1 ≤ 2*log N by linarith)
      (by positivity : 0 ≤ (8:ℝ)*b N)) (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  rw [show 8*(b N:ℝ)*(2*log N)/N = 16*(b N*log N/N) by ring] at he
  linarith only [he,hN]

def Consistent (b r s : ℕ → ℕ) := ∀ δ > 0, ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K,
  ∀ r' s', Errors N k (b N) r r' → Errors N k (b N) s s' →
    |measured r' s' N k - curve N k 1| < δ

theorem necessary {b r s : ℕ → ℕ} (hc : Consistent b r s) : Sparse b := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have hp := hpos
  obtain ⟨K,hK⟩ := hc (min 1 (δ/h)) (by positivity)
  filter_upwards [eventually_ge_atTop K,
      log_large.eventually (eventually_ge_atTop (2*((K+1:ℕ):ℝ)*h))] with N hn hl
  obtain ⟨r',s',hr,hs,he⟩ := bias (m := b N) (Nat.succ_pos K) hl r s
  have ha := hK N hn _ (Nat.le_succ K) r' s' hr hs
  rw [curve,full_contrast (Nat.succ_pos K) hl,one_mul,sub_self,sub_zero] at ha
  have hh := he.trans_lt ((le_abs_self _).trans_lt ha)
  rw [min_lt_iff] at hh
  have ht := hh.resolve_left (not_lt.mpr ((min_le_left ..).trans one_le_two))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg N)) (Nat.cast_nonneg _))]
  exact (div_lt_div_iff_of_pos_right hp).mp (ht.trans_le (min_le_right ..))

theorem sharp (b r s : ℕ → ℕ)
    (hr : ∀ δ > 0, ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, Reliable N k 1 δ r s) :
    Consistent b r s ↔ Sparse b := by
  refine ⟨necessary,fun hb δ hd => ?_⟩
  obtain ⟨A,hA⟩ := hr _ (half_pos hd)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hb.small (half_pos hd))
  refine ⟨max A B,fun N hn k hk r' s' he hf =>
    (hA N (by omega) k (by omega) (b N) r' s' he hf).trans ?_⟩
  linarith only [hB N (by omega)]

end
end Tidal.Sampling
