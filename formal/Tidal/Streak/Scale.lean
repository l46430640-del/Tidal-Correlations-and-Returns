import Tidal.Streak.Edge
import Tidal.Resolution.Anchor

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

variable {E D : Set ℝ} {f : ℝ → ℝ} {l x y L ε : ℝ} {i : ℕ}

def level (p ε : ℝ) := log (m ε)+p*log (log (m ε))

theorem level_top {p : ℝ} (hp : 0 < p) : Tendsto (level p) (𝓝[>] 0) atTop := by
  have h := tendsto_log_atTop.comp m_top
  exact h.atTop_add_atTop ((tendsto_log_atTop.comp h).const_mul_atTop hp)

theorem after_time (h : Echo.Uniform E f) (hl : l ∈ E) (K : ℝ) :
    ∀ᶠ i in atTop, Resolution.count i + K < time (f l) i := by
  have he : 6/5 < Entropy.h := by
    linarith only [Watch.Horizon.speed,log_two_gt_d9,
      log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ 3 by norm_num)]
  have hh := h.regular.limit (Z := fun _ => f l)
    (.of_forall fun _ => mem_image_of_mem f hl) (show Tendsto id (atTop : Filter ℕ) atTop from tendsto_id)
  filter_upwards [hh.eventually_const_lt he,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (5*(4+K))),eventually_gt_atTop 0] with i hi hu hp
  change 6/5 < time (f l) i/(i:ℝ) at hi
  rw [lt_div_iff₀ (by positivity)] at hi
  unfold Resolution.count
  push_cast
  linarith only [hi,hu]

theorem Near.earlier (h : Near L x y ε) (ht : m ε + log L < time x i) {s : ℝ} (hs : 0 < s) :
    Cap (Q x) ε i (splitAt x y) s := by
  have hm : m ε < time x i := by linarith only [ht,log_nonneg h.bound]
  have ha : alarm x ε ≤ i := Nat.sInf_le ((above h.pos).mpr hm.le)
  have hp : splitAt x y ≤ i := by
    by_contra! hh
    have hu := log_le_log (Q_pos ..) (Q_mono x hh.le)
    have he := h.clock.1
    unfold time at ht he
    linarith only [ht,he,hu]
  have early (j : ℕ) (hj : j ≤ i) : rate * (j - (i:ℝ)) < s :=
    (mul_nonpos_of_nonneg_of_nonpos rate_pos.le (sub_nonpos.mpr (Nat.cast_le.mpr hj))).trans_lt hs
  exact ⟨(sub_neg.mpr hm).trans hs,early _ hp,early _ ha⟩

theorem shared_le (hd : bits x i ≠ bits y i) :
    Resolution.shared x y ≤ i :=
  Nat.sInf_le (show Alert.row x i ≠ Alert.row y i from fun he => hd (congrArg Prod.fst he))

theorem Sharp.amplitude (ha : Sharp E f l) (h : Echo.Uniform E f) (hl : l ∈ E)
    (hd : D ⊆ Ioi 0) (ht : ∀ ε ∈ D, l+ε ∈ E) :
    ∀ p > (1:ℝ), ∀ b : ℝ, ∀ᶠ ε in 𝓝[D] 0, ∀ i,
      bits (f l) i ≠ bits (f (l+ε)) i →
      Cap (Q (f l)) ε i (splitAt (f l) (f (l+ε))) (level p ε + b) := by
  intro p hp b
  have hp' := one_pos.trans hp
  obtain ⟨L,_,hc⟩ := comparison h
  have hr := Resolution.shared_top h hl hd ht
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((ha.upper p hp b).and (after_time h hl (log L)))
  have hv := (level_top hp').mono_left (nhdsWithin_mono 0 hd)
  filter_upwards [hr.eventually (eventually_ge_atTop N),hv.eventually (eventually_gt_atTop (-b)),
    self_mem_nhdsWithin] with ε hn' hε he i hi
  have hu := hc l hl ε (hd he) (ht ε he)
  obtain ⟨hx,hy⟩ := hn i (hn'.trans (shared_le hi))
  rcases le_or_gt (Resolution.count i) (m ε) with ha|ha
  · have hj := log_le_log (one_pos.trans (Resolution.count_gt i)) ha
    have hk := log_le_log (one_pos.trans (Resolution.log_count i)) hj
    exact (hx ε (hd he) (ht ε he) hi).mono (by
      unfold edge level
      linarith only [hj,mul_le_mul_of_nonneg_left hk hp'.le])
  exact hu.earlier (by linarith only [ha,hy]) (by linarith only [hε])

theorem level_bound {M : ℝ} (hM : 0 ≤ M) (ht : time x i ≤ M*size i)
    (hm : 1 < m ε) (hu : m ε-time x i < edge 2 i+0) :
    level 1 ε ≤ edge 1 i+2*log (M+3) := by
  have hc := one_pos.trans (Resolution.count_gt i)
  have hl := Resolution.log_count i
  have hg := log_le_sub_one_of_pos hc
  have hv := log_le_sub_one_of_pos (one_pos.trans hl)
  have hk : size i ≤ Resolution.count i := by
    unfold size Resolution.count
    push_cast
    linarith
  have hj : m ε ≤ (M+3)*Resolution.count i := by
    unfold edge at hu
    linarith only [hu,ht,hg,hv,mul_le_mul_of_nonneg_left hk hM]
  have hm' : 1 ≤ M+3 := by linarith
  have h₁ := log_le_log (one_pos.trans hm) hj
  rw [log_mul (by positivity) hc.ne'] at h₁
  have h₂ : log (m ε) ≤ (M+3)*log (Resolution.count i) := by
    linarith only [h₁,log_le_sub_one_of_pos (one_pos.trans_le hm'),
      mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hm')]
  have h₃ := log_le_log (log_pos hm) h₂
  rw [log_mul (by positivity) (one_pos.trans hl).ne'] at h₃
  unfold level edge
  linarith only [h₁,h₃]

theorem Burst.mono {q : ℕ → ℝ} {U V : ℕ → Bool} {H R : ℕ → ℕ} {s t : ℝ}
    (h : Burst q U V H R ε i s) (ht : t ≤ s) : Burst q U V H R ε i t :=
  ⟨h.first,h.later,h.run,ht.trans_lt h.lead.1,ht.trans_lt h.lead.2.1,ht.trans_lt h.lead.2.2⟩

theorem Sharp.unavoidable (ha : Sharp E f l) (h : Echo.Uniform E f) (hl : l ∈ E) :
    ∀ D, RightFull D → ∀ b : ℝ, ∀ δ > 0, ∃ᶠ i in atTop, ∃ ε ∈ D, ε ∈ Ioo 0 δ ∧
      l+ε ∈ E ∧ Burst (Q (f l)) (bits (f l)) (bits (f (l+ε)))
        (digit (f l)) (digit (f (l+ε))) ε i (level 1 ε+b) := by
  intro D hd b δ hδ
  obtain ⟨M,hM,ht⟩ := h.regular.increment
  have h₁ := lt_min hδ (exp_pos (-1))
  apply ((ha.lower D hd (b+2*log (M+3)) _ h₁).and_eventually
    (ha.upper 2 one_lt_two 0)).mono
  rintro i ⟨⟨ε,hε,hh,hy,hb⟩,hu⟩
  obtain ⟨he,hg⟩ := lt_min_iff.mp hh.2
  have hm : 1 < m ε := by
    rw [m,lt_neg,← exp_lt_exp,exp_log hh.1]
    exact hg
  have hw := level_bound hM (Timing.time_bound hM (ht _ (mem_image_of_mem _ hl)) i)
    hm (hu _ hh.1 hy hb.first.1).1
  exact ⟨ε,hε,⟨hh.1,he⟩,hy,hb.mono (by linarith only [hw])⟩

end
end Tidal.Streak
