import Tidal.Echo.Selection
import Tidal.Watch.Protection
import Tidal.Timing.Inverse

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal
open Crossover (Base size size_pos size_le log_size_pos same_Q First)
open Watch (time)

variable {E : Set ℝ} {f : ℝ → ℝ}

theorem Uniform.resolution (h : Uniform E f) :
    ∃ B > 0, ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
      let n := splitAt (f x) (f y)
      |(-log |x-y|)-time (f x) n| ≤ B*log (size n) ∧
      ∀ i : ℕ, Letter.bits (f x) i ≠ Letter.bits (f y) i →
        -log |x-y| ≤ time (f x) i+B*log (size i) := by
  obtain ⟨L,hL,hl⟩ := h.comparison
  obtain ⟨C,hC,hc⟩ := h.regular.guard
  have h₂ := log_two_pos
  refine ⟨C+L/log 2,by positivity,fun x hx y hy hne => ?_⟩
  have he := h.distinct hx hy hne
  have hx' := h.regular.point _ (mem_image_of_mem f hx)
  have hy' := h.regular.point _ (mem_image_of_mem f hy)
  have ht := diverge hx' hy' he
  have hb (i : ℕ) : L ≤ L/log 2*log (size i) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (size_le _)) hL
  have lower (i : ℕ)
      (hd : Letter.bits (f x) i ≠ Letter.bits (f y) i ∨ digit (f x) i ≠ digit (f y) i) :
      -log |x-y| ≤ time (f x) i+(C+L/log 2)*log (size i) := by
    have hf : exp (-time (f x) i-C*log (size i)) < |f x-f y| := by
      by_contra! ha
      rw [abs_sub_comm] at ha
      have hg := hc _ (mem_image_of_mem f hx) 0 i (Nat.zero_le _) (f y)
      rw [show time (f x) 0 = 0 by simp [time,Q,gaussDenoms],
        zero_sub,Nat.sub_zero,Function.iterate_zero_apply] at hg
      exact hd.elim (fun u => u ((hg ha).2 i le_rfl).1.symm)
        (fun u => u ((hg ha).2 i le_rfl).2.symm)
    have hv := log_lt_log (exp_pos _) (hf.trans_le (hl _ hx _ hy).2)
    rw [log_exp,log_mul (exp_pos _).ne' (abs_pos.mpr (sub_ne_zero.mpr hne)).ne',log_exp] at hv
    linarith only [hv,hb i]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,fun i hi => lower i (.inl hi)⟩
  · have hh := log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne))
      ((hl _ hx _ hy).1.trans (mul_le_mul_of_nonneg_left (Watch.diameter hx' hy' ht.1)
        (exp_pos L).le))
    rw [log_mul (exp_pos _).ne' (len_pos _ _).ne',log_exp] at hh
    unfold time
    linarith only [hh,hb (splitAt (f x) (f y)),(log_len (f x) (splitAt (f x) (f y))).1,
      mul_pos hC (log_size_pos (splitAt (f x) (f y)))]
  exact sub_le_iff_le_add'.mpr (lower _ (.inr ht.2))

theorem gain (x : ℝ) {i j : ℕ} (hi : i ≤ j) :
    (j-i-1:ℝ)*log 2 ≤ time x j - time x i := by
  let r := (j-i)/2
  have hr : i+2*r ≤ j := by omega
  have hh : (j:ℝ) ≤ i+2*r+1 := by exact_mod_cast (show j ≤ i+2*r+1 by omega)
  have hq := Q_pos x i
  have he := log_le_log (mul_pos (by positivity) hq) ((Q_growth x i r).trans (Q_mono _ hr))
  rw [log_mul (by positivity) hq.ne',log_pow] at he
  unfold time
  linarith only [he,mul_le_mul_of_nonneg_right hh log_two_pos.le]

theorem Uniform.early (h : Uniform E f) :
    ∃ B > 0, ∀ x ∈ E, ∀ y ∈ E,
      let n := splitAt (f x) (f y)
      ∀ i : ℕ, i+B*log (size n) < n → Letter.bits (f x) i = Letter.bits (f y) i := by
  obtain ⟨C,hC,hc⟩ := h.resolution
  have hp := log_two_pos
  refine ⟨(2*C+1)/log 2,by positivity,fun x hx y hy i hi => ?_⟩
  by_contra he
  obtain ⟨ha,hb⟩ := hc _ hx _ hy (by rintro rfl; exact he rfl)
  let n := splitAt (f x) (f y)
  have hl := log_size_pos n
  have hi' : i ≤ n := by
    exact_mod_cast (le_add_of_nonneg_right
      (show 0 ≤ ((2*C+1)/log 2)*log (size n) by positivity)).trans hi.le
  have hh := log_le_log (size_pos i) (show size i ≤ size n by unfold size; gcongr)
  have hu := log_le_log (by norm_num) (size_le n)
  rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ hp] at hi
  linarith only [gain (f x) hi',hu,hi,hb i he,(abs_le.mp ha).1,
    mul_le_mul_of_nonneg_left hh hC.le]

/-- Either or both initial expansions may vary; the step can have
either sign. At a zero step Lean's real logarithm gives zero. -/
def scale {E : Set ℝ} (q : E × E) := -log |(q.1:ℝ)-q.2|
def fine (E : Set ℝ) : Filter (E × E) := comap scale atTop
def index (f : ℝ → ℝ) (q : E × E) := splitAt (f q.1) (f q.2)

theorem late : Tendsto scale (fine E) atTop := tendsto_comap

theorem different : ∀ᶠ q in fine E, (q.1:ℝ) ≠ q.2 := by
  filter_upwards [late.eventually (eventually_gt_atTop 0)] with q h he
  simp [scale,he] at h

theorem Uniform.lifetime (h : Uniform E f) :
    Tendsto (fun q => (index f q:ℝ)/scale q) (fine E) (𝓝 (1/Entropy.h)) := by
  obtain ⟨B,hB,hb⟩ := h.resolution
  refine Timing.proportion h.regular (Z := fun q => f q.1)
    (.of_forall fun q => mem_image_of_mem _ q.1.2) hB.le late ?_
  filter_upwards [different] with q he
  let n := index f q
  have ht : |scale q-time (f q.1) n| ≤ B*log (size n) := (hb _ q.1.2 _ q.2.2 he).1
  have hu := log_le_log (Q_pos _ _) (Q_mono (f q.1) (Nat.le_succ n))
  have hv := mul_le_mul_of_nonneg_left (log_le_log (size_pos n)
    (show size n ≤ size (n+1) by unfold size; gcongr; omega)) hB.le
  change Timing.Stop B (f q.1) (scale q) n
  constructor
  · linarith only [(abs_le.mp ht).1]
  unfold time at *
  linarith only [hu,hv,(abs_le.mp ht).2]

theorem Uniform.logs (h : Uniform E f) :
    ∀ᶠ q in fine E, 1 ≤ log (scale q) ∧ log (size (index f q+1)) ≤ 2*log (scale q) := by
  filter_upwards [late.eventually (eventually_ge_atTop (exp 1)),
    late.eventually (eventually_ge_atTop (1/Entropy.h+4)),late.eventually (eventually_ge_atTop 1),
    h.lifetime.eventually_le_const (lt_add_of_pos_right _ one_pos)] with q ha hb hc hd
  have ht : 0 < scale q := one_pos.trans_le hc
  rw [div_le_iff₀ ht] at hd
  have he : size (index f q+1) ≤ scale q^2 := by
    unfold size
    push_cast
    nlinarith
  refine ⟨(le_log_iff_exp_le ht).mpr ha,?_⟩
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (size_pos _) he

end
end Tidal.Echo
