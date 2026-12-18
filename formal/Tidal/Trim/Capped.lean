import Tidal.Trim.Tail

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! Capping at B gives conditional mean (1+b) log(B+1) to within two.
The same indicators bound the second moment linearly in B. -/

def cap (n B : ℕ) (x : ℝ) := min (digit x n:ℝ) B
def estimate (n B : ℕ) (x : ℝ) := ∑ k ∈ Finset.range B, chance x n k
def residual (n B : ℕ) (x : ℝ) := cap n B x - estimate n B x

variable {n B : ℕ} {x : ℝ}

theorem cap_sum (n B : ℕ) (x : ℝ) : cap n B x = ∑ k ∈ Finset.range B, event n k x :=
  by simp [cap,event,indicator,hit,nat_min_eq_sum_tails]

theorem cap_sq (n B : ℕ) (x : ℝ) :
    cap n B x^2 = ∑ k ∈ Finset.range B, (2*(k:ℝ)+1)*event n k x := by
  induction B with
  | zero => simp [cap]
  | succ B ih =>
    rw [Finset.sum_range_succ,← ih,cap_sum,Finset.sum_range_succ,← cap_sum]
    by_cases h : x ∈ hit n B
    · have he : cap n B x = B := min_eq_right (Nat.cast_le.mpr (by
        change B+1 ≤ digit x n at h; omega))
      rw [he,event,indicator_of_mem h]
      ring
    rw [event,indicator_of_notMem h]
    ring

theorem cap_past (n B : ℕ) : Past (n+1) (cap n B) := by
  intro x y hx hy h
  rw [cap_sum,cap_sum]
  exact Finset.sum_congr rfl fun _ _ => past_event _ _ _ _ hx hy h

theorem estimate_past (n B : ℕ) : Past n (estimate n B) := by
  intro x y hx hy h
  unfold estimate
  exact Finset.sum_congr rfl fun _ _ => past_chance _ _ _ _ hx hy h

theorem residual_past (n B : ℕ) : Past (n+1) (residual n B) := by
  intro x y hx hy h
  rw [residual,residual,cap_past n B _ _ hx hy h,estimate_past n B _ _ hx hy (h.mono (Nat.le_succ n))]

theorem mcap (n B : ℕ) : Measurable (cap n B) :=
  ((measurable_of_countable (Nat.cast (R := ℝ))).comp (mdigit n)).min measurable_const

theorem mestimate (n B : ℕ) : Measurable (estimate n B) :=
  Finset.measurable_fun_sum (Finset.range B) fun k _ => mchance n k

theorem mresidual (n B : ℕ) : Measurable (residual n B) := (mcap ..).sub (mestimate ..)

theorem log_step {t : ℝ} (ht : 0 < t) :
    log (t+1)-log t ∈ Icc (1/(t+1)) (1/t) := by
  have hp : 0 < t+1 := by positivity
  constructor
  · have h := log_le_sub_one_of_pos (div_pos ht hp)
    rw [log_div ht.ne' hp.ne',show t/(t+1)-1 = -(1/(t+1)) by field_simp; ring] at h
    linarith
  have h := log_le_sub_one_of_pos (div_pos hp ht)
  rw [log_div hp.ne' ht.ne',show (t+1)/t-1 = 1/t by field_simp; ring] at h
  exact h

theorem estimate_error (n B : ℕ) (x : ℝ) :
    |estimate n B x-(1+back x n)*log ((B:ℝ)+1)| ≤ 2 := by
  suffices h : |estimate n B x-(1+back x n)*log ((B:ℝ)+1)| ≤ 2*(1-1/(B+1:ℝ)) by
    linarith [show 0 < 1/(B+1:ℝ) by positivity]
  induction B with
  | zero => simp [estimate]
  | succ B ih =>
    let t : ℝ := B+1
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨hb,hu⟩ := back_range x n
    have hl := log_step ht
    have hc : 1/(t+back x n) ∈ Icc (1/(t+1)) (1/t) :=
      ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
        one_div_le_one_div_of_le ht (by linarith)⟩
    have h : |1/(t+back x n)-(log (t+1)-log t)| ≤ 1/t-1/(t+1) := by
      rw [abs_le]
      constructor <;> linarith only [hl.1,hl.2,hc.1,hc.2]
    have hv : |(1+back x n)*(1/(t+back x n)-(log (t+1)-log t))| ≤
        2*(1/t-1/(t+1)) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+back x n)]
      exact mul_le_mul (by linarith) h (abs_nonneg _) (by norm_num)
    rw [estimate,Finset.sum_range_succ,Nat.cast_succ]
    change |estimate n B x+(1+back x n)/(t+back x n)-(1+back x n)*log (t+1)| ≤ _
    rw [mul_sub,mul_one_div] at hv
    rw [abs_le] at ih hv ⊢
    unfold t at *
    constructor <;> linarith

theorem cap_bound (n B : ℕ) (x : ℝ) : ‖cap n B x‖ ≤ B := by
  rw [Real.norm_of_nonneg (by unfold cap; positivity : 0 ≤ cap n B x)]
  exact min_le_right ..

theorem estimate_bound (n B : ℕ) (x : ℝ) : ‖estimate n B x‖ ≤ 2*B := by
  have h : 0 ≤ estimate n B x := Finset.sum_nonneg fun _ _ => chance_nonneg ..
  rw [Real.norm_of_nonneg h]
  calc
    _ ≤ ∑ _k ∈ Finset.range B, (2:ℝ) := Finset.sum_le_sum fun k _ =>
      (chance_range _ _ _).2.trans (div_le_self (by norm_num) (by simp))
    _ = _ := by simp [mul_comm]

theorem cap_int (n B : ℕ) : Integrable (cap n B) phase :=
  (integrable_const (B:ℝ)).mono' (mcap ..).aestronglyMeasurable (Eventually.of_forall (cap_bound n B))

theorem estimate_int (n B : ℕ) : Integrable (estimate n B) phase :=
  (integrable_const (2*(B:ℝ))).mono' (mestimate ..).aestronglyMeasurable
    (Eventually.of_forall (estimate_bound n B))

theorem residual_int (n B : ℕ) : Integrable (residual n B) phase :=
  (cap_int ..).sub (estimate_int ..)

theorem residual_mul {f : ℝ → ℝ} (hi : Integrable f phase) (n B : ℕ) :
    Integrable (fun x => f x * residual n B x) phase := by
  refine hi.mul_bdd (mresidual _ _).aestronglyMeasurable (c := 3*B) (Eventually.of_forall fun x => ?_)
  exact (norm_sub_le ..).trans (by linarith [cap_bound n B x,estimate_bound n B x])

theorem ortho {f : ℝ → ℝ} (hf : Past n f) (hi : Integrable f phase) (B : ℕ) :
    ∫ x, f x * residual n B x ∂phase = 0 := by
  simp_rw [residual,mul_sub,cap_sum,estimate,Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum _ fun k _ => int_event hi n k)
    (integrable_finsetSum _ fun k _ => int_chance hi n k),
    integral_finsetSum _ (fun k _ => int_event hi n k),
    integral_finsetSum _ (fun k _ => int_chance hi n k)]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun k _ => conditional_hit hf hi k)

theorem second (n B : ℕ) : ∫ x, cap n B x^2 ∂phase ≤ 4*B := by
  simp_rw [cap_sq]
  have hi (k) : Integrable (event n k) phase := (integrable_const _).indicator (mhit ..)
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul _)]
  calc
    _ ≤ ∑ _ ∈ Finset.range B, (4:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [integral_const_mul,event,show (fun _ : ℝ => (1:ℝ)) = 1 from rfl,
        integral_indicator_one (mhit ..)]
      refine (mul_le_mul_of_nonneg_left (probability n k) (by positivity : 0 ≤ 2*(k:ℝ)+1)).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)]
      linarith
    _ = _ := by simp [mul_comm]

theorem residual_sq (n B : ℕ) : ∫ x, residual n B x^2 ∂phase ≤ 4*B := by
  have hh : Integrable (fun x => cap n B x^2) phase := by
    simp_rw [sq]
    exact (cap_int ..).mul_bdd (mcap ..).aestronglyMeasurable (Eventually.of_forall (cap_bound n B))
  have hi : Integrable (fun x => residual n B x^2) phase := by
    simp_rw [sq]
    exact residual_mul (residual_int ..) _ _
  have he := residual_mul (estimate_int n B) n B
  have h0 := ortho (estimate_past n B) (estimate_int ..) B
  have hs (x : ℝ) : residual n B x^2 ≤ cap n B x^2-2*(estimate n B x*residual n B x) := by
    unfold residual
    nlinarith [sq_nonneg (estimate n B x)]
  refine (integral_mono hi (hh.sub (he.const_mul 2)) hs).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub hh (he.const_mul 2),integral_const_mul,h0,mul_zero,sub_zero]
  exact second ..

end
end Tidal.Trim
