import Tidal.Budget.Price
import Tidal.Budget.Last
import Tidal.Streak.Twos
import Tidal.Alert.Band

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Watch (time)
open Echo (splitAt)

/-- Spacing between successive probes. -/
def stride (c m : ℝ) := ⌈c*log m⌉₊

def joint (x y : ℝ) := min (gap x y) (splitAt x y)

/-- Both constant-radius tests cover both splits. -/
def Buffer (x y M H : ℝ) (a : ℕ) :=
  ∀ z ∈ ({x,y} : Set ℝ), ∀ v, |v-gaussMap^[a] z| ≤ exp (H-M) →
    Watch.Horizon.Matches (gaussMap^[a] z) v (max (gap x y) (splitAt x y)-a)

variable {x y ε L M H c p : ℝ} {a : ℕ} {S : Set ℝ}

def levy (m W : ℝ) := log (48*Resolution.count (tune m W))

theorem levy_pos (m W : ℝ) : 0 < levy m W :=
  log_pos (by linarith only [scale (tune m W)])

theorem levy_top {W : ℝ} (h : 0 < W) : Tendsto (fun m => levy m W) atTop atTop := by
  apply tendsto_log_atTop.comp
  refine Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 48) ?_
  refine tendsto_atTop_mono (f := fun m => log m/W) ?_
    (tendsto_log_atTop.atTop_div_const h)
  intro m
  change _ ≤ Resolution.count (tune m W)
  unfold Resolution.count tune
  push_cast
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))

theorem Margin.buffer (h : Margin S) (H : ℝ) :
    ∀ᶠ m in atTop, ∀ W ∈ Icc 1 (log m), ∀ M ≥ reading m W,
      ∀ x ∈ S, ∀ y ∈ S, Point x → Point y →
      Agree (splitAt x y) x y → differs x y (gap x y) →
      ∀ a ≤ joint x y, 2*log m ≤ a → size a ≤ 6*m →
        bill (levy m W) (fun i => Subsequence.letter x (a+i)) (gap x y-a) ≤
          levy m W*W → Buffer x y M H a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop (N:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (H+log 4+100))]
    with m hm hm' hl hc W hW M hM x hx y hy hx' hy' ha hd a h₁ h₂ h₃ h₄ z hz v hv
  let j := tune m W
  have hm₀ := zero_lt_one.trans_le hm
  have hn : N ≤ a := Nat.cast_le.mp (show (N:ℝ) ≤ a by linarith)
  have ht (i : ℕ) (hi : i ∈ Ico (gap x y-a) (max (gap x y) (splitAt x y)-a)) :
      digit (gaussMap^[a] z) i = 2 := by
    have hg : a ≤ gap x y := le_trans h₁ (min_le_left ..)
    have hj : a ≤ splitAt x y := le_trans h₁ (min_le_right ..)
    obtain ⟨hu,hv⟩ := hi
    rw [show digit (gaussMap^[a] z) i = digit z (a+i) by
      rw [digit,digit,add_comm a,Function.iterate_add_apply]]
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact Streak.twin hx' hy' ha hd _ (by omega) (by omega)
    exact Streak.twin hy' hx' ha.symm (Ne.symm hd) _ (by omega) (by omega)
  have hz' : z ∈ S ∧ Point z := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,hx'⟩
    exact ⟨hy,hy'⟩
  have hs : 0 < tilt (Resolution.count j) := by linarith only [(tilt_bounds (scale j)).1]
  have hb : 0 < log (48*Resolution.count j) :=
    log_pos (by linarith only [scale j])
  apply protect hs hb (hz'.2.iter a) (hN a hn z hz'.1 j) ht
    (W := W) ((common_bill z hz a _).trans_le h₄)
  rw [abs_sub_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)) ?_
  have hi : Resolution.count a ≤ 8*m := by
    unfold size at h₃
    unfold Resolution.count
    push_cast
    linarith
  have hw := pays hW hm₀ hl hi hc (le_refl W)
  nth_rw 1 [← exp_log (by norm_num : (0:ℝ) < 4)]
  rw [← exp_add,exp_lt_exp]
  linarith only [hw,hM]

theorem Buffer.start (h : Buffer x y M (L+5) a) (hx : Point x) (hy : Point y)
    (hs : Watch.ScalePair x y ε L) (hd : differs x y (gap x y))
    (ha : Agree a x y) (hg : a ≤ gap x y) (hm : 2*log (m ε) ≤ a) :
    Alert.start x (m ε) M ≤ a := by
  refine max_le (Nat.ceil_le.mpr hm) (Alert.tick_le ?_)
  by_contra! he
  have ht := (Watch.expansion_bounds hx hy ha).2.trans
    (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  rw [mul_assoc,← exp_add] at ht
  have hb : |gaussMap^[a] y-gaussMap^[a] x| ≤ exp (L+5-M) := by
    rw [abs_sub_comm]
    refine ht.trans ?_
    nth_rw 1 [← exp_log (by norm_num : (0:ℝ) < 4)]
    rw [← exp_add,exp_le_exp]
    linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have ho := ((h x (by simp) _ hb).2 (gap x y-a) (by omega)).1
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.sub_add_cancel hg] at ho
  exact hd ho.symm

end
end Tidal.Budget
