import Tidal.Deviation.Survivors

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical

/-- Count broken starts, including those lost off the right boundary.
A single omitted index can affect at most k-1 windows to its left. -/
theorem broken (u : Trial) (k : ℕ) (η : ℝ) (hh : u.holes ≤ η*u.N) :
    let f := indices u.N u.s
    let g := indices u.N u.t
    let bad := (Finset.range u.s.card).filter fun i =>
      u.starts k ≤ i ∨ ∃ j < k, f (i+j) ≠ j+f i ∨ g (i+j) ≠ j+g i
    (bad.card:ℝ) ≤ (2*η*u.N+1)*((k-1:ℕ):ℝ) := by
  intro f g bad
  let holes (g : ℕ → ℕ) (i : ℕ) := offset g (i+(k-1))-offset g i
  have hf := inc u.left
  have hg := inc u.right
  have hb (i : ℕ) (hi : i ∈ bad) :
      (1:ℝ) ≤ (if u.starts k ≤ i then 1 else 0) + (holes f i + holes g i) := by
    have ha : 0 ≤ holes f i := sub_nonneg.mpr (offset_mono hf (Nat.le_add_right i (k-1)))
    have hc : 0 ≤ holes g i := sub_nonneg.mpr (offset_mono hg (Nat.le_add_right i (k-1)))
    split
    · exact le_add_of_nonneg_right (add_nonneg ha hc)
    next hn =>
      obtain ⟨j,hj,h|h⟩ := (Finset.mem_filter.mp hi).2.resolve_left hn
      · rw [zero_add]
        exact (charge hf (fun he => h (contiguous hf he (by omega)))).trans (le_add_of_nonneg_right hc)
      rw [zero_add]
      exact (charge hg (fun he => h (contiguous hg he (by omega)))).trans (le_add_of_nonneg_left ha)
  have he : (∑ i ∈ Finset.range u.s.card, if u.starts k ≤ i then (1:ℝ) else 0) ≤ ((k-1:ℕ):ℝ) := by
    rw [← Finset.sum_filter,show (Finset.range u.s.card).filter (u.starts k ≤ ·) =
      Finset.Ico (u.starts k) u.s.card by ext; simp [and_comm]]
    simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
    norm_cast
    unfold Trial.starts
    omega
  calc
    _ = ∑ _i ∈ bad, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ bad, ((if u.starts k ≤ i then 1 else 0)+(holes f i+holes g i)) :=
      Finset.sum_le_sum hb
    _ ≤ ∑ i ∈ Finset.range u.s.card, ((if u.starts k ≤ i then 1 else 0)+(holes f i+holes g i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      intro i _ _
      exact add_nonneg (by split <;> norm_num) (add_nonneg
        (sub_nonneg.mpr (offset_mono hf (Nat.le_add_right i (k-1))))
        (sub_nonneg.mpr (offset_mono hg (Nat.le_add_right i (k-1)))))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hg' := displacement u.right (k-1)
      rw [← u.equi] at hg'
      unfold Trial.holes at hh
      unfold holes f g
      linarith only [he,hg',displacement u.left (k-1),mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (k-1))]

theorem choices (N : ℕ) (η : ℝ) :
    (keep η N).card = ∑ j ∈ (Finset.range (N+1)).filter (fun j : ℕ => (j:ℝ) ≤ η*N), N.choose j := by
  let f (i : ℕ) : ℕ := if (N:ℝ)-i ≤ η*N then 1 else 0
  have he : (keep η N).card = ∑ s ∈ (Finset.range N).powerset, f s.card := by
    simp [f,keep]
  rw [he,Finset.sum_powerset,Finset.card_range,← Finset.sum_range_reflect
      (fun i => ∑ s ∈ (Finset.range N).powersetCard i, f s.card),Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Finset.sum_powersetCard,Finset.card_range,Nat.add_sub_cancel,Nat.choose_symm h]
  simp only [f,Nat.cast_sub h,sub_sub_cancel]
  split <;> simp

theorem binomial (N : ℕ) (η t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ((keep η N).card:ℝ)^2 ≤ (t^(-η)*(1+t))^(2*N) := by
  have h (s : Finset ℕ) (hs : s ∈ keep η N) : t^(η*N) ≤ t^(N-s.card) := by
    rw [← rpow_natCast t (N-s.card)]
    exact rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by
      rw [Nat.cast_sub (kept_le hs)]
      exact (kept.mp hs).2)
  have h' : ((keep η N).card:ℝ)*t^(η*N) ≤ (1+t)^N := calc
    _ = ∑ _s ∈ keep η N, t^(η*N) := by simp
    _ ≤ ∑ s ∈ keep η N, t^(N-s.card) := Finset.sum_le_sum h
    _ ≤ ∑ s ∈ (Finset.range N).powerset, t^(N-s.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun _ _ _ => pow_nonneg ht.1.le _)
    _ = _ := by simpa using Finset.sum_pow_mul_eq_add_pow (1:ℝ) t (Finset.range N)
  rw [mul_comm 2,pow_mul,mul_pow,rpow_neg ht.1.le,inv_pow,← rpow_mul_natCast ht.1.le,← div_eq_inv_mul]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (rpow_pos_of_pos ht.1 _)).mpr h') _

end
end Tidal.Deviation
