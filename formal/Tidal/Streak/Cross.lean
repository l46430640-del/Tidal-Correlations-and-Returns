import Tidal.Streak.Approach

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

variable {x y u v t L M ε σ : ℝ} {n : ℕ}

theorem monotone (hx : Point x) (hy : Point y) (ha : Agree n x y)
    (hs : Sign σ) (he : 0 < σ*(y-x)) :
    0 < side σ n * (gaussMap^[n] y-gaussMap^[n] x) := by
  have hu : branch x n (gaussMap^[n] x) = x := hx.prefix n
  have hv : branch x n (gaussMap^[n] y) = y := by
    change gaussWord (word x n).val _ = _
    rw [same_word.mp ha]
    exact hy.prefix n
  have ht := hx.iter n
  have hw := hy.iter n
  have hp := len_pos x n
  rcases lt_trichotomy (gaussMap^[n] x) (gaussMap^[n] y) with h|h|h
  · have hg := (mul_pos (half_pos hp) (sub_pos.mpr h)).trans_le
      (secant x n ht.1.1.le hw.1.2.le h)
    rw [hu,hv] at hg
    apply mul_pos _ (sub_pos.mpr h)
    unfold side
    rcases hs with rfl|rfl <;> rcases neg_one_pow_eq_or ℝ n with e|e <;>
      rw [e] at hg ⊢ <;> linarith
  · rw [h,hv] at hu
    simp [hu] at he
  have hg := (mul_pos (half_pos hp) (sub_pos.mpr h)).trans_le
    (secant x n hw.1.1.le ht.1.2.le h)
  rw [hu,hv] at hg
  apply mul_pos_of_neg_of_neg _ (sub_neg.mpr h)
  unfold side
  rcases hs with rfl|rfl <;> rcases neg_one_pow_eq_or ℝ n with e|e <;>
    rw [e] at hg ⊢ <;> linarith

theorem cut (hs : Sign σ) (ha : 0 < σ*(median-u)) (hb : 0 < σ*(v-u))
    (hd : |u-median| < |u-v|) : bit u ≠ bit v := by
  rcases hs with rfl|rfl
  · have hu : u < median := by linarith
    have hv : u < v := by linarith
    rw [abs_of_neg (sub_neg.mpr hu),abs_of_neg (sub_neg.mpr hv)] at hd
    exact by simp [bit,hu,show ¬ v < median by linarith]
  have hu : median < u := by linarith
  have hv : v < u := by linarith
  rw [abs_of_pos (sub_pos.mpr hu),abs_of_pos (sub_pos.mpr hv)] at hd
  exact by simp [bit,hu.not_gt,show v < median by linarith]

def width (x M t : ℝ) (n : ℕ) := t/M/Q x n^2

theorem Near.over (h : Near L x y ε) (hs : Sign σ) (he : 0 < σ*(y-x))
    (ht : t ∈ Ioc (0:ℝ) 1) (hM : 1000*L ≤ M) (hc : Close x σ (t/M^2) n)
    (hh : ε ∈ Ioo (width x M t n/2) (width x M t n)) :
    First (differs x y) n ∧ n ≤ splitAt x y ∧ Q x n ^ 2 * ε < t/M := by
  have hL := h.bound
  have hl := one_pos.trans_le hL
  have hp := ht.1
  have hm : 0 < M := by linarith
  have hq := Q_pos x n
  have hq' := sq_pos_of_pos hq
  have hu : Q x n ^ 2 * ε < t/M := (lt_div_iff₀' hq').mp hh.2
  have hv : L*(t/M) ≤ 1/1000 := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith only [hM,mul_le_mul_of_nonneg_left ht.2 hl.le]
  have hd : |x-y| < len x n/2*(1/10) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (len_bounds x n).1 (by norm_num)) (by norm_num))
    have h₁ := mul_le_mul_of_nonneg_left h.upper hq'.le
    have h₂ := (mul_lt_mul_of_pos_left hu hl).trans_le hv
    field_simp
    linarith only [h₁,h₂]
  have hw : |gaussMap^[n] x-median| < 1/10 := by
    refine hc.2.2.trans_le ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [ht.2,show 1000 ≤ M by linarith]
  obtain ⟨z,hz,hz'⟩ := local_inverse h.left (by norm_num : (0:ℝ)<1/10)
    (by linarith [(abs_lt.mp hw).1,center.1]) (by linarith [(abs_lt.mp hw).2,center.2]) hd
  have hz'' : z ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith [hz.1,hz.2,(abs_lt.mp hw).1,(abs_lt.mp hw).2,center.1,center.2]
  have ha : Agree n x y := same_word.mpr (h.right.eq_word (w := word x n) ⟨z,hz'',hz'⟩).symm
  have h₃ : 16*(t/M^2) < Q x n ^ 2 * |x-y| := by
    have h₂ : t/(2*M) < Q x n ^ 2 * ε := by
      have := hh.1
      unfold width at this
      field_simp at this ⊢
      linarith
    have h₁ : L*(16*(t/M^2)) < t/(2*M) := by
      field_simp
      linarith
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h.lower hq'.le]
  have hv := (Watch.expansion_bounds h.left h.right ha).1
  rw [time,two_mul,exp_add,exp_log hq,← sq] at hv
  have hb := cut (hs.side _) hc.2.1 (monotone h.left h.right ha hs he)
    (hc.2.2.trans_le (h₃.le.trans hv))
  have hn : n ≤ splitAt x y :=
    le_of_not_gt fun h' => h.spec.2.1 (matching h.left h.right ha h')
  obtain ⟨i,rfl,hi⟩ := hc.1
  exact ⟨anchor h.left h.right ha (by omega) hb,hn,hu⟩

theorem width_zero (x : ℝ) (hM : 0 < M) {r : ℕ → ℝ} (hr : Resolution.Scale r) :
    Tendsto (fun n => width x M (r n) n) atTop (𝓝[>] 0) := by
  have hp (n : ℕ) : 0 < width x M (r n) n :=
    div_pos (div_pos (hr n).1 hM) (sq_pos_of_pos (Q_pos ..))
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall hp⟩
  have hu := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (Resolution.denom_top x)).const_div_atTop (1/M)
  refine squeeze_zero (fun n => (hp n).le) (fun n => ?_) hu
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hr n).2 hM.le) (sq_nonneg _)

end
end Tidal.Streak
