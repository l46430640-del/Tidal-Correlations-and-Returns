import Tidal.Timing.Inverse

open Set Filter Topology Real
namespace Tidal.Boundary
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover Timing Watch
open scoped Classical ENNReal

variable {i j n : ℕ} {x M K s : ℝ}

/-- A profile-independent lower slope. Only the possible first unit
digit costs one step. -/
theorem lower (x : ℝ) (h : i ≤ j) :
    log 2 * ((j:ℝ)-i-1) ≤ time x j-time x i := by
  let t := (j-i)/2
  have hg := (Q_growth x i t).trans (Q_mono x (show i+2*t ≤ j by omega))
  have hp := log_le_log (mul_pos (by positivity : (0:ℝ) < 2^t) (Q_pos _ _)) hg
  rw [log_mul (by positivity) (Q_pos _ _).ne',log_pow] at hp
  have ht : (j:ℝ) ≤ i+2*t+1 := by exact_mod_cast (show j ≤ i+2*t+1 by omega)
  unfold time
  linarith only [hp,mul_le_mul_of_nonneg_left ht (log_pos one_lt_two).le]

theorem upper (h : Calm M x) (hi : i ≤ j) :
    time x j-time x i ≤ M*((j:ℝ)-i+log (size i)) := by
  have ht := h i (j-i)
  rw [Nat.add_sub_of_le hi,Nat.cast_sub hi] at ht
  exact ht

theorem slow (h : i ≤ j) (hk : 0 ≤ K) (hi : K ≤ log 2/2 * size i) :
    K*log (size j) ≤ K*log (size i)+log 2/2*((j:ℝ)-i) := by
  have he := log_le_sub_one_of_pos (div_pos (size_pos j) (size_pos i))
  rw [log_div (size_pos _).ne' (size_pos _).ne',← div_self (size_pos i).ne',← sub_div,
    show size j - size i = (j:ℝ)-i by unfold size; ring] at he
  have hn := mul_le_mul_of_nonneg_left he hk
  rw [← mul_div_assoc,le_div_iff₀ (size_pos i)] at hn
  apply le_of_mul_le_mul_right _ (size_pos i)
  linarith only [hn,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem before (h : Stop K x s n) (hk : 0 ≤ K) (he : K ≤ log 2/2 * size i)
    (hi : i ≤ n) : log 2/2 * ((n:ℝ)-i) ≤ s - time x i + log 2 + K*log (size i) := by
  linarith only [h.past,lower x hi,slow hi hk he]

theorem beyond (h : Stop K x s n) (hk : 0 ≤ K) (hi : n+1 ≤ i) :
    log 2 * ((i:ℝ)-((n+1:ℕ):ℝ)-1) ≤ time x i - s + K*log (size i) := by
  have hl := log_le_log (size_pos (n+1)) (show size (n+1) ≤ size i by unfold size; gcongr)
  linarith only [lower x hi,h.future,mul_le_mul_of_nonneg_left hl hk]

theorem fit {u v t d E : ℝ} (hu : u ≤ v) (he : 0 ≤ E)
    (hl : min (u*d) (v*d) ≤ t+E) (hh : t-E ≤ max (u*d) (v*d)) :
    ∃ r ∈ Icc u v, |t-r*d| ≤ E := by
  let y := max (min (u*d) (v*d)) (t-E)
  have hy : y ∈ uIcc (u*d) (v*d) :=
    ⟨le_max_left _ _,max_le (min_le_max) hh⟩
  obtain ⟨r,hr,hr'⟩ := intermediate_value_uIcc
    (f := fun x => x*d) (continuous_id.mul continuous_const).continuousOn hy
  rw [uIcc_of_le hu] at hr
  refine ⟨r,hr,?_⟩
  change r*d = y at hr'
  rw [hr',abs_le]
  constructor <;> linarith only [show y ≤ t+E from max_le hl (by linarith),
    show t-E ≤ y from le_max_right _ _]

/-- Inverting a first passage requires no monotonicity of curvature.
The effective slope is bounded away from zero even if the cutoff and
the reference event are arbitrarily far apart. -/
theorem slope (h : Stop K x s n) (hk : 0 ≤ K) (hc : Calm M x) (hM : 0 ≤ M)
    (he : K ≤ log 2/2 * size i) :
    ∃ r ∈ Icc (log 2/2) (M+log 2/2),
      |s-time x i-r*(((n+1:ℕ):ℝ)-i)| ≤ (K+3*M+2)*log (size i) := by
  have hp := log_pos one_lt_two
  have hu := log_le_log (by norm_num : (0:ℝ) < 2)
    (size_le i)
  have hl := hp.trans_le hu
  have hv := mul_nonneg hM hl.le
  have hw : M ≤ 2*(M*log (size i)) := by
    have hh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [mul_le_mul_of_nonneg_left (hh.trans hu) hM]
  apply fit (by linarith only [hM]) (by positivity)
  · rcases lt_or_ge i (n+1) with hi|hi
    · apply min_le_of_left_le
      push_cast
      linarith only [before h hk he (Nat.le_of_lt_succ hi),hu,hp,hv]
    apply min_le_of_right_le
    have hi' : n ≤ i := Nat.le_of_succ_le hi
    have hy := log_le_log (size_pos n) (show size n ≤ size i by unfold size; gcongr)
    have hz := mul_nonneg hp.le (sub_nonneg.mpr (Nat.cast_le.mpr hi : ((n+1:ℕ):ℝ) ≤ i))
    push_cast at hz ⊢
    linarith only [h.past,upper hc hi',mul_le_mul_of_nonneg_left hy hk,
      mul_le_mul_of_nonneg_left hy hM,hz,hw,hv,hl]
  rcases le_total (n+1) i with hi|hi
  · apply le_max_of_le_left
    have hz := mul_nonneg hp.le (sub_nonneg.mpr (Nat.cast_le.mpr hi : ((n+1:ℕ):ℝ) ≤ i))
    linarith only [beyond h hk hi,hz,hv,hu,hl]
  apply le_max_of_le_right
  linarith only [slow hi hk he,upper hc hi,h.future,hv,hl]

/-- Comparison of a visible count N with a reference index i
whose continuant gives a reading m to logarithmic accuracy. -/
structure Band (B M m s : ℝ) (i N : ℕ) : Prop where
  ahead : i < N → log 2/2 * ((N:ℝ)-i) ≤ s-m+B*log m
  behind : N ≤ i → log 2/2 * ((i:ℝ)-N) ≤ m-s+B*log m
  elapsed : s-m ≤ M * max ((N:ℝ)-i) 0 + B*log m

theorem band {m H r : ℝ} {N : ℕ} (hk : 0 ≤ K) (hu : r ∈ Icc (log 2/2) M)
    (hr : |s-time x i-r*((N:ℝ)-i)| ≤ K*log (size i))
    (hs : log (size i) ≤ 2*log m) (ht : |time x i-m| ≤ H*log m) :
    Band (H+2*K) M m s i N := by
  have hp := log_pos one_lt_two
  have h₀ : |s-m-r*((N:ℝ)-i)| ≤ (H+2*K)*log m := by
    rw [show s-m-r*((N:ℝ)-i) = (time x i-m)+(s-time x i-r*((N:ℝ)-i)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ht,hr,mul_le_mul_of_nonneg_left hs hk]
  obtain ⟨hl,hh⟩ := abs_le.mp h₀
  constructor
  · intro hi
    linarith only [hl,mul_le_mul_of_nonneg_right hu.1 (sub_nonneg.mpr (Nat.cast_le.mpr hi.le))]
  · intro hi
    linarith only [hh,mul_le_mul_of_nonpos_right hu.1 (sub_nonpos.mpr (Nat.cast_le.mpr hi))]
  have ha := mul_le_mul_of_nonneg_left (le_max_left ((N:ℝ)-i) 0) ((half_pos hp).le.trans hu.1)
  linarith only [hh,ha,mul_le_mul_of_nonneg_right hu.2 (le_max_right ((N:ℝ)-i) 0)]

namespace Band

variable {B m : ℝ} {N P : ℕ} (h : Band B M m s i N)
include h

theorem paired (g : Band B M m s i P) : Band B M m s i (min N P) := by
  rcases min_choice N P with e|e <;> rwa [e]

theorem intact (hs : s ≤ m-B*log m) : N ≤ i := by
  by_contra! he
  have hp := mul_pos (half_pos (log_pos one_lt_two)) (sub_pos.mpr (Nat.cast_lt.mpr he))
  linarith only [hs,hp,h.ahead he]

theorem locate : |(N:ℝ)-i| ≤ (|s-m|+B*log m)/(log 2/2) := by
  rw [le_div_iff₀ (half_pos (log_pos one_lt_two))]
  rcases lt_or_ge i N with he|he
  · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr he))]
    linarith only [le_abs_self (s-m),h.ahead he]
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr he))]
  linarith only [neg_le_abs (s-m),h.behind he]

theorem new {K : ℝ} (hM : 0 < M) (hl : 0 < log m) (hk : 0 < K)
    (hs : m+(M*K+B)*log m ≤ s) : K*log m ≤ (N:ℝ)-i := by
  have hh : K*log m ≤ max ((N:ℝ)-i) 0 := by
    apply le_of_mul_le_mul_left _ hM
    linarith only [h.elapsed,hs]
  exact (le_max_iff.mp hh).resolve_right (mul_pos hk hl).not_ge

end Band

end
end Tidal.Boundary
