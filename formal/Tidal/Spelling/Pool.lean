import Tidal.Spelling.Metric

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

open Alternation (squares approx)

variable {x y L σ p b : ℝ} {k n : ℕ} {u : ℕ → Bool} {S : Set ℝ}

private theorem unit_rate (hx : 12/5 ≤ x) : x*squares x ≤ 5/4 := by
  have hp : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_left (Alternation.bounds (by linarith : 2 ≤ x)).2 hp.le).trans ?_
  rw [approx,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (x-12/5),hx]

private theorem high_rate (hx : 3 ≤ x) : x*squares x ≤ 1189/1000 := by
  have hp : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_left (Alternation.bounds (by linarith : 2 ≤ x)).2 hp.le).trans ?_
  rw [approx,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (x-3),hx]

theorem strip_rate {r : ℝ} (hr' : 0 ≤ r) (hw : Portion r u k S)
    (hp : 0 ≤ p) (hb : 12/5 ≤ b) (ht : u 0 = true → 3 ≤ b) :
    volume (strip false p b S) ≤ ENNReal.ofReal (1189/1000/(b+p)*(r*peak k)) := by
  have hh : 0 < b+p := by linarith
  refine (strip_size false _ hp (by linarith : 1 ≤ b)).trans ?_
  have hs : 0 ≤ squares (b+p) := tsum_nonneg fun i => by positivity
  have hv := (unit_rate (show 12/5 ≤ b+p by linarith))
  cases he : u 0 with
  | true =>
    have hr := high_rate (show 3 ≤ b+p by linarith [ht he])
    refine (mul_le_mul_right hw.amount _).trans ?_
    rw [← ENNReal.ofReal_mul hs]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((le_div_iff₀' hh).mpr hr)
      (mul_nonneg hr' (peak_pos k).le))
  | false =>
    refine (mul_le_mul_right (hw.zero he) _).trans ?_
    rw [← ENNReal.ofReal_mul hs,← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hr' (peak_pos k).le)
    rw [le_div_iff₀' hh]
    linarith only [hv]

private theorem strip_start (hy : Point y) (hb : letter y n = true) :
    12/5 ≤ recip y n ∧ (letter y (n+1) = true → 3 ≤ recip y n) := by
  have he : gaussMap^[n] y < median := of_decide_eq_true hb
  have ht := one_div_lt_one_div_of_lt (hy.iter n).1.1 he
  rw [Fluctuation.mark.2.2] at ht
  rw [recip]
  refine ⟨by linarith [threshold.1.1],fun h => ?_⟩
  have hv : gaussMap^[n+1] y < median := of_decide_eq_true h
  rw [hy.reciprocal] at ht ⊢
  have hd : 2 < digit y n := by exact_mod_cast (show (2:ℝ) < digit y n by linarith)
  have hj : (3:ℝ) ≤ digit y n := by exact_mod_cast (show 3 ≤ digit y n by omega)
  linarith only [hj,(hy.iter (n+1)).1.1]

private theorem periphery (hf : Financed σ x n S L True)
    (ha : ∀ y ∈ S, Point y) (hc : ∀ y ∈ S, y ∈ cyl x n) (hd : 1000000000 ≤ digit x n)
    (hy : y ∈ S) :
    1/(recip y n+past x n) ≤ Q x n^2*L+1/1000000000 := by
  have hq := sq_pos_of_pos (Q_pos x n)
  rw [← sub_le_iff_le_add,← div_le_iff₀' hq]
  refine hf y hy _ (fun z hz hz' he => ?_)
  rw [div_le_iff₀' hq,coordinate (ha _ hy) hz.other (hc _ hy) hz']
  refine le_trans ?_ (le_abs_self _)
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by norm_num)
  have hv : (1000000000:ℝ) ≤ digit x n := by exact_mod_cast hd
  rw [recip,hz.other.reciprocal,he trivial]
  linarith only [hv,(hz.other.iter (n+1)).1.1,(past_range x n).1]

/-- If the old digit is large and even one new digit is small,
place all exits at this depth in a common interval. -/
theorem pooled {r : ℝ} (hr' : 0 ≤ r) (hf : Financed σ x n S L True) (hk : 0 < k) (hl : 0 ≤ L)
    (ha : ∀ y ∈ S, Point y) (hc : ∀ y ∈ S, y ∈ cyl x n)
    (hb : ∀ y ∈ S, letter y n = true)
    (hd : 1000000000 ≤ digit x n) (he : ∃ y ∈ S, digit y n < 10000)
    (hs : Portion r u k (gaussMap^[n+1] '' S)) :
    volume S ≤ ENNReal.ofReal (1.199*(r*peak k)*L) := by
  let R := (fun y => recip y n) '' S
  let b := sInf R
  let p := past x n
  have hp : 0 ≤ p := (past_range x n).1
  obtain ⟨v,hv,hdv⟩ := he
  have hr : R.Nonempty := ⟨_,v,hv,rfl⟩
  have h₀ : 12/5 ≤ b := le_csInf hr (by
    rintro _ ⟨y,hy,rfl⟩
    exact (strip_start (ha _ hy) (hb _ hy)).1)
  have h₁ : u 0 = true → 3 ≤ b := by
    intro h
    refine le_csInf hr ?_
    rintro _ ⟨y,hy,rfl⟩
    exact (strip_start (ha _ hy) (hb _ hy)).2
      ((head_tail hk (hs.letters (mem_image_of_mem _ hy))).1.trans h)
  have hmin (y) (hy : y ∈ S) : b ≤ recip y n :=
    csInf_le (show BddBelow R from ⟨12/5,by
      rintro _ ⟨z,hz,rfl⟩
      exact (strip_start (ha _ hz) (hb _ hz)).1⟩) (mem_image_of_mem _ hy)
  have hu : b+p ≤ 10002 := by
    have hh : (digit v n:ℝ) < 10000 := by exact_mod_cast hdv
    have hv' := hmin v hv
    rw [recip,(ha _ hv).reciprocal] at hv'
    linarith only [hh,hv',((ha _ hv).iter (n+1)).1.2,show p ≤ 1 from (past_range x n).2]
  have hq := sq_pos_of_pos (Q_pos x n)
  have ht : 0 < Q x n^2*L+1/1000000000 := by positivity
  have hi : 1/(Q x n^2*L+1/1000000000)-p ≤ b := by
    refine le_csInf hr ?_
    rintro _ ⟨y,hy,rfl⟩
    have h := periphery hf ha hc hd hy
    have he : 0 < recip y n+p := by linarith [hmin _ hy]
    rw [sub_le_iff_le_add,div_le_iff₀ ht,mul_comm]
    exact (div_le_iff₀ he).mp h
  have hv' : 1189/1000/(b+p) ≤ 1.199*(Q x n^2*L) := by
    rw [div_le_iff₀ (by linarith : 0 < b+p)]
    rw [sub_le_iff_le_add,div_le_iff₀ ht] at hi
    linarith only [hi,hu]
  let F (y) := 1/(recip y n+p)
  have hh : F '' S ⊆ strip false p b (gaussMap^[n+1] '' S) := by
    rintro _ ⟨y,hy,rfl⟩
    have hx := ha _ hy
    have hg := hmin _ hy
    rw [recip,hx.reciprocal] at hg
    refine ⟨_,⟨mem_image_of_mem _ hy,(hx.iter _).1⟩,digit y n,hg,?_⟩
    rw [inverse,if_neg Bool.false_ne_true,add_right_comm]
    simp only [F,recip,hx.reciprocal]
  refine (pull (F := F) (by positivity : 0 ≤ 1/Q x n^2) ?_).trans
    ((mul_le_mul_right ((measure_mono hh).trans (strip_rate hr' hs hp h₀ h₁)) _).trans ?_)
  · intro y hy z hz
    rw [one_div,le_inv_mul_iff₀ hq]
    exact (coordinate (ha _ hy) (ha _ hz) (hc _ hy) (hc _ hz)).le
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [one_div,inv_mul_le_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_right hv' (mul_nonneg hr' (peak_pos k).le)]

end
end Tidal.Spelling
