import Tidal.Sharp.Descent

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

variable {a : Train} {C : ℝ}

theorem positive (h : Controlled a C) : 0 < C := by
  have ht : 0 < a.T 0 := by linarith [(h.late.sizes 0).1]
  linarith only [h.late.energy 0,mul_pos ht ((a.vpos 0).trans (a.vlt 0))]

theorem upper (h : Controlled a C) (j i : ℕ) :
    log (a.T i) + potential a i ≤ log (a.T j) := by
  have ht : 0 < a.T i := by linarith [(h.late.sizes i).1]
  have hh := (a.vpos i).trans (a.vlt i)
  have he : a.T i * a.H i ≤ a.T j := by
    linarith only [positive h,h.late.energy i,(h.late.sizes j).2.1]
  have hs : 0 ≤ Shadow.scale (Shadow.phase a.r i) :=
    log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have hl := log_le_log (mul_pos ht hh) he
  rw [log_mul ht.ne' hh.ne'] at hl
  unfold potential Shadow.base
  linarith only [hs,hl,Train.Bpos (a := a) (3/2) i]

theorem lower (h : Controlled a C) (j : ℕ) :
    -2*log (a.T j) - 4 ≤ potential a j := by
  obtain ⟨ht,_,_,_,he⟩ := h.late.sizes j
  have hp : 0 < a.T j := by linarith
  have hh := (a.vpos j).trans (a.vlt j)
  have h1 := log_nonneg ((h.late.speed j).trans
    (mul_le_mul_of_nonneg_right (a.vlt j).le (sq_nonneg _)))
  rw [log_mul hh.ne' (by positivity),log_pow,Nat.cast_ofNat] at h1
  have hb : a.B (3/2) j ≤ 1/8 := by
    rw [Train.B,Shadow.budget,exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hs : Shadow.scale (Shadow.phase a.r j) ≤ 1 := by
    obtain ⟨hx,hy⟩ := closed a.r j
    unfold Shadow.scale
    exact (log_le_sub_one_of_pos (by positivity)).trans (by nlinarith)
  unfold potential Shadow.base
  linarith only [h1,hb,hs]

def cost (T : ℝ) (m : ℕ) := 8 + 3*log T + 2*log m

theorem logarithmic (h : Controlled a C) {j i m : ℕ} (hm : 0 < m)
    (hi : potential a j ≤ potential a i + 2*log (weight m) + 2*log 2) :
    log (a.T i) ≤ cost (a.T j) m := by
  have h1 := log_le_log (zero_lt_one.trans_le (weight_one hm))
    (show weight m ≤ 2*m by unfold weight; linarith)
  rw [log_mul (by norm_num) (by positivity)] at h1
  unfold cost
  linarith only [hi,h1,upper h j i,lower h j,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem cost_pos (h : Controlled a C) (j : ℕ) {m : ℕ} (hm : 0 < m) :
    0 < cost (a.T j) m := by
  have ht := log_pos (show 1 < a.T j by linarith [(h.late.sizes j).1])
  have hm' := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  unfold cost
  positivity

theorem linear_form (h : Controlled a C) (j : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    1 ≤ 1024*C*m*cost (a.T j) m^3*|(m:ℝ)*Shadow.phase a.r j-n| := by
  obtain ⟨i,_,hx,hp⟩ := reduce h j hm hn
  have hc := positive h
  have hc' := cost_pos h j hm
  have hl := log_pos (show 1 < a.T i by linarith [(h.late.sizes i).1])
  have hy : Shadow.phase a.r i ≤ 8*m*|(m:ℝ)*Shadow.phase a.r j-n| :=
    hx.trans (mul_le_mul_of_nonneg_right (by unfold weight; linarith) (abs_nonneg _))
  apply (phase_lower h i).trans
  calc
    _ ≤ 128*C*cost (a.T j) m^3*(8*m*|(m:ℝ)*Shadow.phase a.r j-n|) := by
      apply mul_le_mul _ hy (closed _ _).1 (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (logarithmic h hm hp) 3)
        (by positivity)
    _ = _ := by ring

/-- A uniform logarithmic Diophantine bound, including moving thresholds.
The loss in the denominator is only logarithmic beyond exponent two. -/
theorem diophantine (h : Controlled a C) (j : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    1/(1024*C*m^2*cost (a.T j) m^3) ≤ |Shadow.phase a.r j - n/(m:ℝ)| ∧
    1/(1024*C*m*n*cost (a.T j) m^3) ≤ |Shadow.q a.r j - m/(n:ℝ)| := by
  have hc := positive h
  have hp := cost_pos h j hm
  have hx := h.late.regular.exactPhase j
  have hu := linear_form h j hm hn
  have hm' : 0 < (m:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply hu.trans
    rw [show m*Shadow.phase a.r j-n = m*(Shadow.phase a.r j-n/(m:ℝ)) by field_simp,
      abs_mul,abs_of_pos hm']
    exact le_of_eq (by ring)
  · rw [div_le_iff₀ (by positivity)]
    apply hu.trans
    have hi : m*Shadow.phase a.r j-n =
        -((n:ℝ)*Shadow.phase a.r j*(Shadow.q a.r j-m/(n:ℝ))) := by
      have := hx.1
      unfold Shadow.q
      field_simp
      ring
    rw [hi,abs_neg,abs_mul,abs_of_pos (mul_pos hn' hx.1)]
    linarith only [mul_le_mul_of_nonneg_right hx.2.le
      (show 0 ≤ 1024*C*m*n*cost (a.T j) m^3*|Shadow.q a.r j-m/(n:ℝ)| by positivity)]

/-- Both heights can move. Only their product enters the cost beyond
the factor of order T cubed from the logarithmic Diophantine bound. -/
theorem joint_separation (C : ℝ) :
    ∀ᶠ T in atTop, ∀ (a : Train) (j m n : ℕ) (B : ℝ), Controlled a C → a.T j = T →
      0 < m → 0 < n → B ≤ 2*T → (m:ℝ)*n ≤ exp (B-4*log T) →
      exp (-B) < |Shadow.q a.r j-m/(n:ℝ)| := by
  filter_upwards [eventually_ge_atTop 8,eventually_gt_atTop (1024*C*8^3)]
    with T ht hT a j m n B h hj hm hn hB he
  subst T
  have hc := positive h
  have hd := cost_pos h j hm
  have hp : 1 < a.T j := by linarith
  have hl : log (m:ℝ) ≤ B-4*log (a.T j) := by
    rw [log_le_iff_le_exp (by positivity)]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg m)
      (show 1 ≤ (n:ℝ) by exact_mod_cast hn)).trans he
  have hx : cost (a.T j) m ≤ 8*a.T j := by
    unfold cost
    linarith only [hl,hB,ht,log_pos hp]
  have hu := zero_lt_one.trans hp
  have hf : 1024*C*cost (a.T j) m^3 < exp (4*log (a.T j)) := by
    rw [show (4:ℝ) = (4:ℕ) by norm_num,← log_pow,exp_log (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hx 3) (by positivity)).trans_lt ?_
    rw [mul_pow,← mul_assoc,pow_succ _ 3,mul_comm (_^3)]
    exact mul_lt_mul_of_pos_right hT (by positivity)
  apply lt_of_lt_of_le _ (diophantine h j hm hn).2
  rw [exp_neg,inv_eq_one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  calc
    _ = (1024*C*cost (a.T j) m^3)*(m*(n:ℝ)) := by ring
    _ < exp (4*log (a.T j))*exp (B-4*log (a.T j)) :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hf he (by positivity) (by positivity)
    _ = _ := by rw [← exp_add,add_sub_cancel]

/-- Uniform separation for all rational tests of height at most exp(γ T). -/
theorem separation {γ : ℝ} (hγ : γ < 1) (C : ℝ) :
    ∃ A : ℝ, ∀ (a : Train) (j m n : ℕ), Controlled a C → A ≤ a.T j → 0 < m → 0 < n →
      (m:ℝ) ≤ exp (γ*a.T j) → (n:ℝ) ≤ exp (γ*a.T j) →
      exp (-((1+γ)*a.T j)) < |Shadow.q a.r j-m/(n:ℝ)| := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((joint_separation C).and
    (Selection.log_dominated 1 (4/(1-γ))))
  refine ⟨A,fun a j m n h hj hm hn hm' hn' => ?_⟩
  obtain ⟨hs,hc⟩ := hA _ hj
  have ht := zero_lt_two.trans_le (h.late.sizes j).1
  refine hs a j m n _ h rfl hm hn (by linarith only [mul_lt_mul_of_pos_right hγ ht]) ?_
  apply (mul_le_mul hm' hn' (by positivity) (by positivity)).trans
  rw [← exp_add,exp_le_exp]
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hγ)] at hc
  linarith only [hc]

end
end Tidal.Sharp
