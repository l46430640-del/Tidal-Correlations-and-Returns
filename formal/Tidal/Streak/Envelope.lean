import Tidal.Streak.Burst
import Tidal.Streak.Protect

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

variable {E : Set ℝ} {f : ℝ → ℝ} {r : ℕ → ℝ} {x y l L ε s : ℝ} {i : ℕ}

def Cap (q : ℕ → ℝ) (ε : ℝ) (i p : ℕ) (s : ℝ) :=
  m ε - 2*log (q i) < s ∧ rate*(p-(i:ℝ)) < s ∧ rate*(trigger q ε-(i:ℝ)) < s

theorem Near.cap (h : Near L x y ε) (hb : bits x i ≠ bits y i)
    (hs : cost L < s) (ht : m ε-time x i < s-cost L) :
    Cap (Q x) ε i (splitAt x y) s := by
  change m ε-time x i < s ∧ rate*(splitAt x y-(i:ℝ)) < s ∧
    rate*(alarm x ε-(i:ℝ)) < s
  have hc := cost_nonneg h.bound
  have hu : rate*(splitAt x y-(i:ℝ)) < s-rate*slack L := by
    rcases le_total i (splitAt x y) with he|he
    · have hl := h.bound
      have hh := log_le_log (one_pos.trans_le hl) (show L ≤ 80*L by linarith)
      unfold cost at ht
      linarith only [ht,h.ceiling he hb,hh]
    have hv := mul_nonpos_of_nonneg_of_nonpos rate_pos.le
      (sub_nonpos.mpr (Nat.cast_le (α := ℝ) |>.mpr he))
    have hi := log_nonneg (show 1 ≤ 80*L by linarith [h.bound])
    unfold cost at hs
    linarith only [hv,hs,hi,log_two_pos]
  exact ⟨by linarith only [ht,hc],by linarith only [hu,mul_pos rate_pos (slack_pos h.bound)],
    by linarith only [hu,mul_le_mul_of_nonneg_left (abs_le.mp h.locate).2 rate_pos.le]⟩

def Bounded (E : Set ℝ) (f : ℝ → ℝ) (r : ℕ → ℝ) (l : ℝ) :=
  ∀ b : ℝ, ∀ᶠ i in atTop, ∀ ε > 0, l+ε ∈ E → bits (f l) i ≠ bits (f (l+ε)) i →
    Cap (Q (f l)) ε i (splitAt (f l) (f (l+ε))) (-log (r i)+b)

theorem bounded_on (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    (hr : Resolution.Scale r) (hs : Summable r) :
    ∀ᵐ l ∂volume.restrict E, Bounded E f r l := by
  obtain ⟨L,_,hc⟩ := comparison h
  have hu : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs.tendsto_atTop_zero,.of_forall fun i => (hr i).1⟩
  filter_upwards [ae_restrict_mem he,protected_on h he hf (fun n => (hr n).1) hs]
    with l hl hp b
  filter_upwards [hp (exp (cost L-b)) (exp_pos _),
    (m_top.comp hu).eventually (eventually_gt_atTop (cost L-b))] with i hi ht ε hε hy hb
  change cost L-b < -log (r i) at ht
  apply (hc _ hl _ hε hy).cap hb (by linarith)
  have hv := hi _ hy hb
  rw [sub_add_cancel_left,abs_neg,abs_of_pos hε] at hv
  have hr' := (hr i).1
  have hq := Q_pos (f l) i
  have hd := log_lt_log (by positivity) hv
  rw [log_mul (exp_pos ..).ne' hr'.ne',log_exp,log_mul (by positivity) hε.ne',log_pow] at hd
  push_cast at hd
  unfold m time
  linarith only [hd]

theorem excluded (hu : Bounded E f r l) (hl : Bursts E f r l) : False := by
  have h₀ : RightFull univ := by simp [RightFull]
  obtain ⟨i,⟨ε,_,hε,he,hh⟩,hi⟩ :=
    ((hl _ h₀ 0 1 one_pos).and_eventually (hu 0)).exists
  exact (hi ε hε.1 he hh.first.1).1.not_ge hh.lead.1.le

/-- One power of r, in contrast to the square for the first change
in a length. The same excess describes the clock, the lead over the
integer prediction, and the number of intervening common lengths. -/
theorem test (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    (hr : Resolution.Scale r) :
    ∀ᵐ l ∂volume.restrict E,
      (Summable r ↔ Bounded E f r l) ∧ (¬Summable r ↔ Bursts E f r l) := by
  by_cases hs : Summable r
  · filter_upwards [bounded_on h he hf hr hs] with l hl
    exact ⟨iff_of_true hs hl,iff_of_false (not_not.mpr hs) (excluded hl)⟩
  filter_upwards [bursts h he hf hr hs] with l hl
  exact ⟨iff_of_false hs (fun hu => excluded hu hl),iff_of_true hs hl⟩

end
end Tidal.Streak
