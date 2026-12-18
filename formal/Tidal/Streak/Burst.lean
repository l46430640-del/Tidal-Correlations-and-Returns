import Tidal.Streak.Cross
import Tidal.Streak.Direction
import Tidal.Resolution.Records

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

variable {E : Set ℝ} {f : ℝ → ℝ} {r : ℕ → ℝ} {x y l L ε : ℝ} {i : ℕ}

def trigger (q : ℕ → ℝ) (ε : ℝ) := sInf {k | 1 ≤ ε*q k^2}

def Lead (q : ℕ → ℝ) (ε : ℝ) (i p : ℕ) (s : ℝ) :=
  s < m ε - 2*log (q i) ∧ s < rate*(p-(i:ℝ)) ∧ s < rate*(trigger q ε-(i:ℝ))

structure Burst (q : ℕ → ℝ) (U V : ℕ → Bool) (D H : ℕ → ℕ) (ε : ℝ) (i : ℕ) (s : ℝ) :
    Prop where
  first : First (fun j => U j ≠ V j) i
  later : i ≤ Echo.firstLength D H
  run : Run U V D H i (Echo.firstLength D H)
  lead : Lead q ε i (Echo.firstLength D H) s

theorem slack_pos (h : 1 ≤ L) : 0 < slack L :=
  add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (log_nonneg h) log_two_pos.le)

def cost (L : ℝ) := log (80*L)+2*log 2+rate*slack L

theorem cost_nonneg (h : 1 ≤ L) : 0 ≤ cost L := by
  have h₁ := log_nonneg (show 1 ≤ 80*L by linarith)
  exact add_nonneg (add_nonneg h₁ (mul_nonneg zero_le_two log_two_pos.le))
    (mul_nonneg rate_pos.le (slack_pos h).le)

theorem Near.burst (h : Near L x y ε) (hx : Base x) (hy : Base y)
    (hf : First (differs x y) i) (hi : i ≤ splitAt x y) {s : ℝ}
    (hs : s+cost L < m ε-time x i) :
    Burst (Q x) (bits x) (bits y) (digit x) (digit y) ε i s := by
  obtain ⟨hu,hb⟩ := h.band hx hy hi hf.1
  refine ⟨hf,hi,hu,?_⟩
  change s < m ε-time x i ∧ s < rate*(splitAt x y-(i:ℝ)) ∧
    s < rate*(alarm x ε-(i:ℝ))
  constructor
  · linarith only [cost_nonneg h.bound,hs]
  unfold cost at hs
  constructor
  · linarith only [hs,(abs_le.mp hb).2,mul_pos rate_pos (slack_pos h.bound)]
  linarith only [hs,(abs_le.mp hb).2,mul_le_mul_of_nonneg_left
    (abs_le.mp h.locate).1 rate_pos.le]

/-- The quantifier over sets of density one comes after the choice
of base: no such thinning can suppress these early discrepancies. -/
def Bursts (E : Set ℝ) (f : ℝ → ℝ) (r : ℕ → ℝ) (l : ℝ) :=
  ∀ D, RightFull D → ∀ b : ℝ, ∀ δ > 0, ∃ᶠ i in atTop, ∃ ε ∈ D, ε ∈ Ioo 0 δ ∧
    l+ε ∈ E ∧ Burst (Q (f l)) (bits (f l)) (bits (f (l+ε)))
      (digit (f l)) (digit (f (l+ε))) ε i (-log (r i)+b)

theorem signs (hr : Resolution.Scale r) (hd : ¬Summable r) :
    ∀ᵐ x ∂phase, ∀ σ, Sign σ → ∀ M : ℕ, 100 ≤ (M:ℝ) →
      ∃ᶠ i in atTop, Close x σ (r i/(M:ℝ)^2) i := by
  have ha (σ : ℝ) (hs : Sign σ) : ∀ᵐ x ∂phase, ∀ M : ℕ, 100 ≤ (M:ℝ) →
      ∃ᶠ i in atTop, Close x σ (r i/(M:ℝ)^2) i := by
    rw [ae_all_iff]
    intro M
    by_cases hM : 100 ≤ (M:ℝ)
    · filter_upwards [approach hr hd hs hM] with x hx _
      exact hx
    exact .of_forall fun _ hh => (hM hh).elim
  filter_upwards [ha 1 (.inl rfl),ha (-1) (.inr rfl)] with x h₁ h₂ σ hs
  rcases hs with rfl|rfl
  · exact h₁
  exact h₂

theorem bursts (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    (hr : Resolution.Scale r) (hd : ¬Summable r) :
    ∀ᵐ l ∂volume.restrict E, Bursts E f r l := by
  obtain ⟨L,hL,hc⟩ := comparison h
  obtain ⟨_,ht⟩ := Resolution.fiber h he hf
  have hb := ht.pull base_ae
  filter_upwards [orientation h he,hb,ht.pull (signs hr hd),
    right_fibres (P := fun _ m => Base (f m)) he (.of_forall fun _ => hb)]
    with l ho hx ha hw D hD b δ hδ
  obtain ⟨hl,F,_,hp,hF,hy⟩ := hw
  obtain ⟨σ,hσ,hv⟩ := ho
  obtain ⟨d,hd',hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  obtain ⟨M,hM⟩ := exists_nat_gt (max (1000*L) (exp (b+cost L)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hM
  have hm : 0 < (M:ℝ) := by linarith
  have hn := width_zero (f l) hm hr
  have hi := ha σ hσ M (by linarith)
  have hg := hn.eventually (full_band (full_inter hD hF))
  have hd₁ : 0 < d := hd'
  apply ((hi.and_eventually hg).and_eventually ((tendsto_nhdsWithin_iff.mp hn).1.eventually_lt_const
    (lt_min hδ hd₁))).mono
  rintro i ⟨⟨hi,ε,hε,hε'⟩,hu⟩
  have hpos : 0 < ε := hp hε.2
  have he := hε'.2.trans hu
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  obtain ⟨hmem,hty⟩ := hy ε hε.2
  have hn' := hc l hl ε hpos hmem
  obtain ⟨h₃,h₄,h₅⟩ := hn'.over hσ (hh ⟨hpos,he₂⟩ hmem) (hr i) h₁.le hi hε'
  refine ⟨ε,hε.1,⟨hpos,he₁⟩,hmem,hn'.burst hx hty h₃ h₄ ?_⟩
  have hq := Q_pos (f l) i
  have hh₁ := log_lt_log (by positivity) h₅
  rw [log_mul (by positivity) hpos.ne',log_pow,log_div (hr i).1.ne' hm.ne'] at hh₁
  have hh₂ := log_lt_log (exp_pos _) h₂
  rw [log_exp] at hh₂
  push_cast at hh₁
  unfold m time
  linarith only [hh₁,hh₂]

end
end Tidal.Streak
