import Tidal.Sampling.Processing

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory
open scoped Classical ENNReal

/-! A wrong count is a substitution, with no bound on its size.
The errors on the two sides can be chosen after seeing both lists. -/

variable {α β : Type*} {N k j m : ℕ} {r r' s s' : ℕ → ℕ} {w : ℝ}

theorem mem_changes {f g : ℕ → α} {i : ℕ} :
    i ∈ changes N f g ↔ i < N ∧ f i ≠ g i := by
  simp only [changes,Finset.mem_filter,Finset.mem_range]

theorem changes_pair (N : ℕ) (f f' : ℕ → α) (g g' : ℕ → β) :
    (changes N (pairs f g) (pairs f' g')).card ≤
      (changes N f f').card + (changes N g g').card := by
  refine (Finset.card_le_card (t := changes N f f' ∪ changes N g g') ?_).trans
    (Finset.card_union_le ..)
  intro i hi
  simp only [mem_changes,pairs,ne_eq,Prod.mk.injEq,Finset.mem_union] at hi ⊢
  tauto

theorem window_errors (hj : j ≤ k) (r r' : ℕ → ℕ) (N : ℕ) :
    (changes N (block j r) (block j r')).card ≤ (changes (N+k-1) r r').card * j := by
  let f (p : ℕ × ℕ) := p.1-p.2
  let a := changes (N+k-1) r r' ×ˢ Finset.range j
  refine le_trans (b := (a.image f).card) (Finset.card_le_card ?_) ?_
  · intro i hi
    obtain ⟨hi,he⟩ := mem_changes.mp hi
    obtain ⟨u,hu⟩ := Function.ne_iff.mp he
    refine Finset.mem_image.mpr ⟨(i+u.val,u.val),
      Finset.mem_product.mpr ⟨mem_changes.mpr ⟨?_,hu⟩,
        Finset.mem_range.mpr u.isLt⟩,Nat.add_sub_cancel ..⟩
    change i+u.val < N+k-1
    omega
  simpa [a] using (Finset.card_image_le (s := a) (f := f))

theorem emp_changes (N : ℕ) (f g : ℕ → α) :
    |empirical N f - empirical N g| ≤ (changes N f g).card * (log N+1) / N := by
  rw [empirical,empirical,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  exact div_le_div_of_nonneg_right (sensitivity ..) (Nat.cast_nonneg _)

theorem limited (N : ℕ) (f f' : ℕ → α) (g g' : ℕ → β) :
    |information N f g - information N f' g'| ≤
      2*((changes N f f').card + ((changes N g g').card:ℝ))*(log N+1)/N := by
  have hh := emp_changes N (pairs f g) (pairs f' g')
  have ha : ((changes N (pairs f g) (pairs f' g')).card:ℝ) ≤
      (changes N f f').card + ((changes N g g').card:ℝ) := by
    exact_mod_cast changes_pair N f f' g g'
  have hb := hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (add_nonneg (log_nat_nonneg _) zero_le_one)) (Nat.cast_nonneg _))
  unfold information
  rw [sub_sub_sub_comm,add_sub_add_comm]
  refine (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (emp_changes ..) (emp_changes ..))) hb) |>.trans_eq ?_
  ring

def Errors (N k m : ℕ) (r s : ℕ → ℕ) := (changes (N+k-1) r s).card ≤ m

theorem stability (hj : j ≤ k) (hl : (j:ℝ) ≤ 2 * reach N j)
    (hr : Errors N k m r r') (hs : Errors N k m s s') :
    |measured r' s' N j - measured r s N j| ≤ 8 * m * (log N+1) / N := by
  have he : (↑(changes N (block j r) (block j r')).card : ℝ) +
      (changes N (block j s) (block j s')).card ≤ 2*m*(j:ℝ) := by
    have h₁ := (window_errors hj r r' N).trans (Nat.mul_le_mul_right _ hr)
    have h₂ := (window_errors hj s s' N).trans (Nat.mul_le_mul_right _ hs)
    rw [mul_assoc, two_mul]
    exact_mod_cast add_le_add h₁ h₂
  have hh := (limited N (block j r) (block j r') (block j s) (block j s')).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hl
        (by positivity))) zero_le_two)
      (add_nonneg (log_nat_nonneg _) zero_le_one)) (Nat.cast_nonneg _))
  rw [abs_sub_comm,measured,measured,← sub_div,abs_div,abs_of_nonneg (reach_pos N j)]
  rcases (reach_pos N j).eq_or_lt with hv|hv
  · rw [← hv,div_zero]
    exact div_nonneg (by have := log_nat_nonneg N; positivity) (Nat.cast_nonneg _)
  rw [div_le_iff₀ hv]
  exact hh.trans_eq (by ring)

theorem monotone_blocks (hj : j ≤ k) (N : ℕ) (r s : ℕ → ℕ) :
    information N (block j r) (block j s) ≤ information N (block k r) (block k s) := by
  have he (x : ℕ → ℕ) (i l : ℕ) (h : block k x i = block k x l) :
      block j x i = block j x l :=
    funext fun u => congrFun h (Fin.castLE hj u)
  exact process N (he r) (he s)

theorem longer (hj : j ≤ k) (hw : 0 < j) (hl : log N ≤ j*h)
    (r s : ℕ → ℕ) (w : ℝ) (hp : 0 < log N) :
    |measured r s N k - curve N k w| ≤ |measured r s N j - curve N j w| := by
  have hk := hw.trans_le hj
  have ha := hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hpos.le)
  rw [curve,curve,no_contrast hk ha,no_contrast hw hl,mul_zero,sub_zero,measured,measured,
    reach_full hl hj,reach_full hl le_rfl]
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hp).mpr (upper ..))),
    abs_of_nonpos (sub_nonpos.mpr ((div_le_one hp).mpr (upper ..)))]
  exact neg_le_neg ((sub_le_sub_iff_right _).mpr (div_le_div_of_nonneg_right
    (monotone_blocks hj N r s) hp.le))

theorem robust (hl : 1 ≤ log N) (w : ℝ)
    (hr : Errors N k m r r') (hs : Errors N k m s s') :
    |measured r' s' N k - curve N k w| ≤
      |measured r s N (min k ⌈log N⌉₊) - curve N (min k ⌈log N⌉₊) w| +
        8 * m * (log N+1) / N := by
  let j := min k ⌈log N⌉₊
  have hp : 0 < log N := zero_lt_one.trans_le hl
  have ha : (j:ℝ) ≤ 2 * reach N j := by
    have he : (j:ℝ) ≤ (⌈log N⌉₊:ℝ) := Nat.cast_le.mpr (min_le_right ..)
    unfold reach
    rw [mul_min_of_nonneg _ _ zero_le_two,le_min_iff]
    constructor
    · linarith only [le_mul_of_one_le_right (Nat.cast_nonneg j) speed,Nat.cast_nonneg (α := ℝ) j]
    linarith only [hl,he,Nat.ceil_lt_add_one hp.le]
  have hb : |measured r' s' N k - curve N k w| ≤
      |measured r' s' N j - curve N j w| := by
    unfold j
    rcases le_total k ⌈log N⌉₊ with hh|hh
    · rw [min_eq_left hh]
    rw [min_eq_right hh]
    exact longer hh (Nat.ceil_pos.mpr hp) ((Nat.le_ceil _).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) speed)) _ _ _ hp
  rw [add_comm]
  exact hb.trans ((abs_sub_le _ (measured r s N j) _).trans
    (add_le_add (stability (min_le_left ..) ha hr hs) le_rfl))

def trim (N k : ℕ) := min k ⌈log N⌉₊

theorem same_contrast (hl : 1 ≤ log N) (k : ℕ) :
    contrast N (trim N k) = contrast N k := by
  rcases le_total k ⌈log N⌉₊ with he|he
  · rw [trim,min_eq_left he]
  have hh := (Nat.le_ceil (log N)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) speed)
  have hp := Nat.ceil_pos.mpr (zero_lt_one.trans_le hl)
  rw [trim,min_eq_right he,no_contrast hp hh,no_contrast (hp.trans_le he)
    (hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hpos.le))]

theorem large (K : ℕ) : ∃ B : ℕ, ∀ N ≥ B, ∀ k ≥ B,
    1 ≤ log N ∧ K ≤ N ∧ K ≤ k ∧ K ≤ trim N k := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (log_large.eventually (eventually_ge_atTop (max 1 (K:ℝ))))
  refine ⟨max K J,fun N hn k hk => ?_⟩
  obtain ⟨hh,hu⟩ := max_le_iff.mp (hJ N (by omega))
  have hh' : K ≤ ⌈log N⌉₊ := Nat.cast_le (α := ℝ) |>.mp (hu.trans (Nat.le_ceil _))
  exact ⟨hh,by omega,by omega,le_min (by omega) hh'⟩

def Reliable (N k : ℕ) (w δ : ℝ) (r s : ℕ → ℕ) :=
  ∀ m r' s', Errors N k m r r' → Errors N k m s s' →
    |measured r' s' N k - curve N k w| < δ + 8 * m * (log N+1) / N

theorem Reliable.exact {δ : ℝ} (h : Reliable N k w δ r s) :
    |measured r s N k - curve N k w| < δ := by
  simpa using h 0 r s (by simp [Errors,changes]) (by simp [Errors,changes])

theorem reliable {δ : ℝ} (hl : 1 ≤ log N)
    (he : |measured r s N (trim N k) - curve N k w| < δ) :
    Reliable N k w δ r s := by
  intro m r' s' hr hs
  refine (robust hl w hr hs).trans_lt (add_lt_add_left ?_ _)
  change |measured r s N (trim N k) - curve N (trim N k) w| < δ
  rwa [curve,same_contrast hl]

end
end Tidal.Sampling
