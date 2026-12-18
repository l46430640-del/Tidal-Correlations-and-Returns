import Tidal.Spelling.Step

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Alternation Mixing Deviation Fluctuation Subsequence

private theorem first : stationary 1 = 1/2 := by
  have he : stroke 1 = cell true := by
    ext x
    change (∀ i < 1, Subsequence.letter x i = alternating i) ↔ x < median
    simp [Subsequence.letter,alternating,bit]
  rw [stationary,← stroke_eq,he]
  exact fair true

private theorem trial_mass (k : ℕ) : stationary k = ∫ x in stroke k, trial 0 x ∂γ := by
  have he : stationary k = ∫ _x in stroke k, (1:ℝ) ∂γ := by
    rw [setIntegral_const,smul_eq_mul,mul_one,stroke_eq]
    rfl
  rw [he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
  have := hx.1
  simp [trial,add_pos_of_pos_of_nonneg one_pos this.le |>.ne']

private theorem quotients {x : ℝ} (hx : x ∈ Icc (12/5:ℝ) 3) :
    2/x ∈ Icc (1.61*squares x) (1.69*squares x) := by
  obtain ⟨hl,hu⟩ := hx
  obtain ⟨ha,hb⟩ := Alternation.bounds (x := x) (by linarith)
  have hp : 0 < x := by linarith
  constructor
  · refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1.61)).trans ?_
    unfold approx
    field_simp
    nlinarith only [hl,sq_nonneg (x-12/5)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1.69))
  unfold approx
  field_simp
  nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

private theorem compare_heads {x : ℝ} (hx : x ∈ J) (hm : median < x) :
    push true (trial 0) x ∈ Icc (1.61*push true (kernel 0) x)
      (1.69*push true (kernel 0) x) := by
  rw [fraction le_rfl hx,ones (by simp [I] : (0:ℝ) ∈ I) hx,firstYes,if_neg hm.not_ge,add_zero]
  have he := quotients (x := (↑(1:ℕ):ℝ)+1+x) (by
    push_cast
    constructor <;> linarith [cut_range.1,hx.2])
  have hp : 0 ≤ (1+x)/2 := by linarith [hx.1]
  rw [show (1+x)/((↑(1:ℕ):ℝ)+1+x) =
    (1+x)/2*(2/((↑(1:ℕ):ℝ)+1+x)) by ring]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left he.1 hp,mul_le_mul_of_nonneg_left he.2 hp]

/-- One inverse step directly compares frequency with phase length.
It is the same estimate for every word beginning with 10. -/
private theorem ratio (k : ℕ) :
    stationary (k+2) ∈ Icc (1.61*score 0 (stroke (k+2))) (1.69*score 0 (stroke (k+2))) := by
  have h₀ : (0:ℝ) ∈ I := by simp [I]
  have ht := trial_test (le_refl (0:ℝ))
  have ha := measurable false (stroke_meas (k+1))
  rw [trial_mass,recurrence,score,move ht _ ha,move (test h₀) _ ha,
    ← integral_const_mul,← integral_const_mul]
  have hn : ∀ᵐ x ∂γ, x ≠ median := by simp [ae_iff]
  have hi := (pushed ht true).integrable.integrableOn (s := prepend false (stroke (k+1)))
  have hj := (pushed (test h₀) true).integrable.integrableOn (s := prepend false (stroke (k+1)))
  have he : ∀ᵐ x ∂γ.restrict (prepend false (stroke (k+1))), x ∈ J ∧ median < x := by
    filter_upwards [ae_restrict_mem ha,ae_restrict_of_ae ae_gaussMeasure_mem_unit,
      ae_restrict_of_ae hn] with x hx hu hm
    exact ⟨hu,lt_of_le_of_ne (le_of_not_gt (by simpa [bit] using hx.1)) hm.symm⟩
  exact ⟨integral_mono_ae (hj.const_mul _) hi (he.mono fun _ h => (compare_heads h.1 h.2).1),
    integral_mono_ae hi (hj.const_mul _) (he.mono fun _ h => (compare_heads h.1 h.2).2)⟩

theorem density {k : ℕ} (hk : 0 < k) :
    stationary k ∈ Icc (1.16*peak k) (1.22*peak k) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  cases i with
  | zero =>
    rw [first,first_peak]
    constructor <;> linarith only [cut_range.1,cut_range.2]
  | succ k =>
    have he := ratio k
    rw [score_zero,← mul_div_assoc,← mul_div_assoc] at he
    have hp := (peak_pos (k+2)).le
    constructor
    · refine le_trans ?_ he.1
      rw [le_div_iff₀ (mul_pos two_pos log_two_pos)]
      linarith only [mul_le_mul_of_nonneg_right log_two_lt_d9.le hp,hp]
    refine he.2.trans ?_
    rw [div_le_iff₀ (mul_pos two_pos log_two_pos)]
    linarith only [mul_le_mul_of_nonneg_right log_two_gt_d9.le hp,hp]

private theorem tangent {x : ℝ} (hx : x ∈ J) (hb : bit x = true) :
    action 0 x ≤ 3/5-1/3*kernel 0 x := by
  have ha := hx.1
  have hu : x ≤ 0.415 := by linarith only [cut_range.2,show x < median from of_decide_eq_true hb]
  have hp : 0 ≤ x*(41-43*x-68*x^2-20*x^3) := by
    refine mul_nonneg ha.le ?_
    linarith only [hu,pow_le_pow_left₀ ha.le hu 2,pow_le_pow_left₀ ha.le hu 3]
  simp only [action,kernel,zero_mul,add_zero,one_pow,div_one]
  field_simp
  linarith only [hp]

/-- The frequency of the next word fits below the impossibility
bound for this word. The intercept is integrated exactly. -/
theorem next_frequency {k : ℕ} (hk : 0 < k) :
    stationary (k+1) < 249/500*peak k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ht := (test (by simp [I] : (0:ℝ) ∈ I)).integrable.integrableOn (s := stroke (i+1))
  have hu : stationary (i+2) ≤ 3/5*stationary (i+1)-1/3*score 0 (stroke (i+1)) := by
    rw [trial_mass,unit_action le_rfl]
    have he : 3/5*stationary (i+1) = ∫ _x in stroke (i+1), (3/5:ℝ) ∂γ := by
      rw [setIntegral_const,smul_eq_mul,mul_comm,stroke_eq]
      rfl
    rw [he,score,← integral_const_mul,← integral_sub (integrable_const _) (ht.const_mul _)]
    refine integral_mono_ae (action_int le_rfl _) ((integrable_const _).sub (ht.const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit,
      ae_restrict_mem (stroke_meas (i+1))] with x hx h
    exact tangent hx (h 0 (by omega))
  rw [score_zero] at hu
  have hp := peak_pos (i+1)
  have hl : 0.72*peak (i+1) ≤ peak (i+1)/(2*log 2) := by
    rw [le_div_iff₀ (mul_pos two_pos log_two_pos)]
    linarith only [mul_le_mul_of_nonneg_right log_two_lt_d9.le hp.le,hp]
  linarith only [hu,hl,hp,(density (Nat.succ_pos i)).2]

end
end Tidal.Spelling
