import Tidal.Sampling.Deviation
import Tidal.Watch.Expansion

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

variable {N k l m : ℕ} {δ : ℝ} {p : Pair}

theorem Checked.score_bound (hc : Checked N.sqrt p)
    (hpos : 0 < max k l) (hk : max k l ≤ N) :
    |total N (sample k l p) - ∫ q, total N (sample k l q) ∂invariant| ≤
      2/(log N+1)*(N*max (k:ℝ) l) := by
  have hh : (N,k,l) ∈ tests N.sqrt := by
    simp only [tests,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_sqrt' _,(le_max_left k l |>.trans hk).trans_lt (Nat.lt_succ_sqrt' _),
      (le_max_right k l |>.trans hk).trans_lt (Nat.lt_succ_sqrt' _)⟩,by
        rw [sq]; exact Nat.sqrt_le _,hpos,hk⟩
  have he : p ∉ bad N k l := fun h => hc (mem_iUnion₂.mpr ⟨_,hh,h⟩)
  have hn := hpos.trans_le hk
  have ha := norm_pos hn hpos
  replace he := lt_of_not_ge (show ¬slack N ≤
      |score N (max k l) k l p - ∫ q, score N (max k l) k l q ∂invariant| from he)
  unfold score at he
  rw [integral_div,← sub_div,abs_div,abs_of_pos ha,div_lt_iff₀ ha] at he
  apply he.le.trans_eq
  rw [slack,normFactor,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
  have hb := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  field_simp

theorem log_cost :
    Tendsto (fun k : ℕ => log (256+2*k)/k) atTop (𝓝 0) := by
  have hm : Tendsto (fun k : ℕ => (256:ℝ)+2*k) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have he := (tendsto_pow_log_div_mul_add_atTop (1/2) (-128) 1 (by norm_num)).comp hm
  apply he.congr
  intro k
  simp only [Function.comp_apply,pow_one,show (1:ℝ)/2*(256+2*k)+ -128 = k by ring]

theorem allowance {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, K ≤ N → ∀ m : ℕ, K ≤ m →
      2/(log (N:ℝ)+1)*m + (2*(meanError m+meanError 0)+log (256+2*m)+2) ≤ δ*m := by
  have ht := (tendsto_atTop_add_const_right _ 1
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop 2
  have hl := (((meanError_small.add (tendsto_natCast_atTop_atTop.const_div_atTop
    (meanError 0))).const_mul 2).add log_cost).add (tendsto_natCast_atTop_atTop.const_div_atTop 2)
  simp only [add_zero,mul_zero] at hl
  obtain ⟨K,hK⟩ := eventually_atTop.mp (((ht.eventually_le_const (half_pos hd)).and
    (hl.eventually_le_const (half_pos hd))).and (eventually_gt_atTop (0:ℕ)))
  refine ⟨K,(hK _ le_rfl).2,fun N hN m hm => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (hK _ hN).1.1 (Nat.cast_nonneg m)
  have h₂ := (hK _ hm).1.2
  rw [← add_div,← mul_div_assoc,← add_div,← add_div] at h₂
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (hK m hm).2
  simp only [Function.comp_apply] at h₁
  linarith only [h₁,(div_le_iff₀ hp).mp h₂]

def reach (N k : ℕ) := min ((k:ℝ)*h) (log N)

def column (x : ℝ) (k i : ℕ) := word (gaussMap^[i] x) k

theorem left_total (N k : ℕ) (p : Pair) :
    total N (sample k 0 p) = total N (column p.1 k) := by
  apply same_total
  intro i j
  constructor
  · exact fun h => congrArg Prod.fst h
  intro he
  exact Prod.ext he (same_word.mp (fun _ h => False.elim (Nat.not_lt_zero _ h)))

theorem right_total (N k : ℕ) (p : Pair) :
    total N (sample 0 k p) = total N (column p.2 k) := by
  apply same_total
  intro i j
  constructor
  · exact fun h => congrArg Prod.snd h
  intro he
  exact Prod.ext (same_word.mp (fun _ h => False.elim (Nat.not_lt_zero _ h))) he

def Accurate (p : Pair) (N k : ℕ) (r : ℝ) :=
  |total N (column p.1 k)-N*reach N k| ≤ r ∧
  |total N (column p.2 k)-N*reach N k| ≤ r ∧
  |total N (sample k k p)-N*reach N (2*k)| ≤ r

theorem centered (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ N ≥ K, ∀ m ≥ K, m ≤ N → ∀ p, Checked N.sqrt p →
      Accurate p N m (δ*N*m) := by
  obtain ⟨K,hK,ha⟩ := allowance hd
  refine ⟨K,hK,fun N hN m hm hu p hc => ?_⟩
  have hm' := hK.trans_le hm
  have hn := hK.trans_le hN
  have hsum (k : ℕ) (hk : k = 0 ∨ k = m) :
      meanError k ≤ meanError m + meanError 0 := by
    rcases hk with rfl|rfl
    · exact le_add_of_nonneg_left (meanError_nonneg _)
    exact le_add_of_nonneg_right (meanError_nonneg _)
  have aux (k l : ℕ) (hk : k = 0 ∨ k = m) (hl : l = 0 ∨ l = m) (he : max k l = m) :
      |total N (sample k l p) - N*target N k l| ≤ δ*N*m := by
    have hb := hc.score_bound (show 0 < max k l by omega) (by omega)
    rw [← Nat.cast_max,he] at hb
    have hh := expected (show k ≤ m by omega) (show l ≤ m by omega) hn
    refine (abs_sub_le _ _ _).trans ((add_le_add hb hh).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (ha N hN m hm) (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left (hsum k hk) (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left (hsum l hl) (Nat.cast_nonneg N)]
  refine ⟨?_,?_,?_⟩
  · simpa [target,reach,left_total] using aux m 0 (.inr rfl) (.inl rfl) (by simp)
  · simpa [target,reach,right_total] using aux 0 m (.inl rfl) (.inr rfl) (by simp)
  simpa [target,reach,two_mul] using aux m m (.inr rfl) (.inr rfl) (by simp)

theorem reach_full (h₁ : log N ≤ m*h) (hm : m ≤ k) : reach N k = log N :=
  min_eq_right (h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hpos.le))

/-- Beyond log N digits it suffices to increase the block length:
refining a partition cannot lower its empirical entropy. -/
theorem Accurate.extend {r : ℝ} (ha : Accurate p N m r)
    (hm : m ≤ k) (hs : log N ≤ m*h) : Accurate p N k r := by
  have aux {α β : Type} (f : ℕ → α) (g : ℕ → β)
      (hh : ∀ i j, g i = g j → f i = f j)
      (he : |total N f-N*log N| ≤ r) : |total N g-N*log N| ≤ r := by
    rw [abs_of_nonpos (sub_nonpos.mpr (total_mem ..).2)] at he ⊢
    exact (neg_le_neg (sub_le_sub (refine_total N f g hh) le_rfl)).trans he
  have hw (x : ℝ) (i j : ℕ) (he : column x k i = column x k j) :
      column x m i = column x m j :=
    same_word.mp ((same_word.mpr he).mono hm)
  unfold Accurate at ha ⊢
  rw [reach_full hs le_rfl,reach_full hs (k := 2*m) (by omega)] at ha
  rw [reach_full hs hm,reach_full hs (k := 2*k) (by omega)]
  exact ⟨aux _ _ (hw p.1) ha.1,aux _ _ (hw p.2) ha.2.1,aux _ _ (fun i j h =>
    Prod.ext (hw p.1 i j (congrArg Prod.fst h)) (hw p.2 i j (congrArg Prod.snd h))) ha.2.2⟩

theorem Accurate.enlarge {r s : ℝ} (ha : Accurate p N k r) (he : r ≤ s) :
    Accurate p N k s := ⟨ha.1.trans he,ha.2.1.trans he,ha.2.2.trans he⟩

theorem speed : 1 ≤ h := by linarith only [Watch.Horizon.speed,log_three_gt_d9]

theorem log_large : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem checked_entropy (hd : 0 < δ) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, ∀ p, Checked N.sqrt p →
      Accurate p N k (δ*N*reach N k) := by
  obtain ⟨M,hM,ha⟩ := centered (half_pos hd)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (log_large.eventually (eventually_ge_atTop (M:ℝ)))
  refine ⟨max J M,fun N hN k hk p hc => ?_⟩
  have hn : 0 < N := by omega
  have hl := hJ N (by omega)
  have h₁ : 1 ≤ log N := (show (1:ℝ) ≤ M by exact_mod_cast hM).trans hl
  let m := min k ⌈log N⌉₊
  have h₂ := Nat.le_ceil (log N)
  have hm : M ≤ m := le_min (by omega) (Nat.cast_le.mp (hl.trans h₂))
  have h₃ : m ≤ N := (min_le_right ..).trans (Nat.ceil_le.mpr
    ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)))
  have h₄ : (m:ℝ) ≤ 2 * reach N k := by
    have he : (m:ℝ) ≤ k := Nat.cast_le.mpr (min_le_left ..)
    have ht : (m:ℝ) < log N + 1 := (Nat.cast_le.mpr
      (min_le_right ..)).trans_lt (Nat.ceil_lt_add_one (by linarith))
    unfold reach
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (by nlinarith only [he,speed,Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  have hv := (ha N (by omega) m hm h₃ p hc).enlarge
    (show δ/2*N*m ≤ δ*N*reach N k by
      linarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ δ*N by positivity)])
  rcases le_total k ⌈log N⌉₊ with hu|hu
  · rwa [show m = k from min_eq_left hu] at hv
  have hh : log N ≤ m := by simpa only [m,min_eq_right hu]
  exact hv.extend (min_le_left ..) (hh.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) speed))

end
end Tidal.Sampling
