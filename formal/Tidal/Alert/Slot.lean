import Tidal.Alert.Comparison

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)

def power (b : ℝ) (a : ℕ) := exp (b*a)
def slot (b K m : ℝ) := ⌈log (m+K*log m)/b⌉₊

variable {b K m : ℝ}

theorem slot_enough (hb : 0 < b) (K m : ℝ) : m+K*log m ≤ power b (slot b K m) := by
  by_cases hp : 0 < m+K*log m
  · apply (log_le_iff_le_exp hp).mp
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp (Nat.le_ceil _)
  exact (le_of_not_gt hp).trans (exp_pos _).le

/-- The interval of possible first reports has width less than one
before rounding up. -/
theorem slot_bounds (hb : 0 < b) (hK : 0 < K) :
    ∀ᶠ m : ℝ in atTop, 1 ≤ log m ∧ 0 < m-K*log m ∧
      log m / b ≤ slot b K m ∧ (slot b K m:ℝ) < log (m-K*log m)/b + 2 := by
  have hd : 0 < exp b-1 := sub_pos.mpr (one_lt_exp_iff.mpr hb)
  filter_upwards [eventually_ge_atTop (exp 1),Selection.log_dominated 1 (2*K),
    Selection.log_dominated 1 ((exp b+1)*K/(exp b-1))] with m h₁ h₂ h₃
  have hm := (exp_pos _).trans_le h₁
  have h₄ := (le_log_iff_exp_le hm).mpr h₁
  rw [pow_one] at h₂ h₃
  have hp : 0 < K*log m := mul_pos hK (zero_lt_one.trans_le h₄)
  have hx : 0 < m-K*log m := by linarith
  have hy : 0 < m+K*log m := by linarith
  have he := log_le_log hm (le_add_of_nonneg_right hp.le)
  have hu : log (m+K*log m) ≤ b+log (m-K*log m) := by
    apply (log_le_iff_le_exp hy).mpr
    rw [exp_add,exp_log hx]
    rw [div_mul_eq_mul_div,div_le_iff₀ hd] at h₃
    linarith only [h₃]
  refine ⟨h₄,hx,(div_le_div_of_nonneg_right he hb.le).trans (Nat.le_ceil _),?_⟩
  have hv := Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans (h₄.trans he)) hb.le)
  have hw : log (m+K*log m)/b ≤ 1+log (m-K*log m)/b := by
    rw [div_le_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne',one_mul]
    exact hu
  unfold slot
  linarith only [hv,hw]

def factor (b : ℝ) := (h+1)*(1/b+2)

theorem slot_late (hb : 0 < b) (hK : 0 < K) : Tendsto (slot b K) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact tendsto_atTop_mono' atTop ((slot_bounds hb hK).mono (fun _ h => h.2.2.1))
    (tendsto_log_atTop.atTop_div_const hb)

theorem slot_small (hb : 0 < b) (hK : 0 < K) :
    ∀ᶠ m : ℝ in atTop, (slot b K m:ℝ) ≤ (1/b+2)*log m := by
  filter_upwards [slot_bounds hb hK] with m hm
  obtain ⟨h₁,h₂,_,h₃⟩ := hm
  have he := div_le_div_of_nonneg_right
    (log_le_log h₂ (sub_le_self _ (mul_pos hK (zero_lt_one.trans_le h₁)).le)) hb.le
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  linarith only [h₁,h₃,he]

variable {ι α : Type} {l : Filter ι} {f : Bool × ℕ → α}
  {x y u : ι → ℝ} {n d : ι → ℕ} {S : Set ℝ}

theorem Comparison.early (c : Comparison l S f x y u n d) (hb : 0 < b) (hK : 0 < K) :
    ∀ᶠ i in l, slot b K (u i) < d i ∧
      ∀ a ≤ slot b K (u i), time (x i) a ≤ factor b*log (u i) := by
  have hs := (slot_late hb hK).comp c.late
  have ht := c.regular.limit (c.sites.mono fun _ h => h.1) hs
  have hv := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp c.late).const_mul (1/b+2)
  rw [mul_zero] at hv
  filter_upwards [hv.eventually_lt c.extent (one_div_pos.mpr hpos),
    ht.eventually_lt_const (lt_add_of_pos_right _ one_pos),
    c.late.eventually (slot_small hb hK),c.late.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_gt_atTop 0)] with i h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply, id_eq,← mul_div_assoc] at h₁ h₂ h₅
  refine ⟨Nat.cast_lt.mp (h₃.trans_lt ((div_lt_div_iff_of_pos_right h₄).mp h₁)),?_⟩
  intro a ha
  rw [div_lt_iff₀ (by positivity : 0 < (slot b K (u i):ℝ))] at h₂
  have hw : time (x i) a ≤ time (x i) (slot b K (u i)) :=
    mul_le_mul_of_nonneg_left (log_le_log (Q_pos _ _) (Q_mono _ ha)) zero_le_two
  rw [factor,mul_assoc]
  exact hw.trans (h₂.le.trans (mul_le_mul_of_nonneg_left h₃ (by have := hpos; positivity)))

end
end Tidal.Alert
