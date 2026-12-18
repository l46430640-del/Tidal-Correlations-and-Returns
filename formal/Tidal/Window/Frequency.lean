import Tidal.Window.Duration

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

open MeasureTheory

namespace Span

variable {A C x : ℝ} {b : Logbook A C x}

/-- A lower bound on natural density; existence of a limit is not required. -/
def frequencyAtLeast (P : ℕ → Prop) (a : ℝ) :=
  ∀ d < a, ∀ᶠ N in atTop, d < together P P N

theorem lower_density {P Q : ℕ → Prop} {a : ℝ} (h : ∀ᶠ i in atTop, P i → Q i)
    (hp : Tendsto (together P P) atTop (𝓝 a)) : frequencyAtLeast Q a := by
  have ht := replace_together (.of_forall fun _ => Iff.rfl)
    (f := P) (g := fun i => P i ∧ Q i) (h.mono fun _ hi => and_iff_left_of_imp hi) hp
  intro d hd
  filter_upwards [ht.eventually_const_lt hd] with N hn
  refine hn.trans_le (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity))
  intro i _
  split_ifs <;> grind

theorem ranks (h : Marginal b) {u v : ℝ} (hl : 0 ≤ u) (hr : v ≤ 1) (hv : u < v) :
    let P i := b.rank i ∈ Ioo u v
    Tendsto (together P P) atTop (𝓝 (v-u)) := by
  let S := Ioo u v
  have he (a : ℝ) : ∀ᵐ z ∂phase, z ≠ a := by
    rw [ae_iff]
    simp
  have hc : ∀ᵐ z ∂phase, ContinuousAt (S.indicator (1 : ℝ → ℝ)) z := by
    filter_upwards [he u,he v] with z hz h'
    rcases hz.lt_or_gt with ha|ha
    · exact (continuousAt_const (y := (0:ℝ))).congr ((eventually_lt_nhds ha).mono
        fun i hi => (indicator_of_notMem (s := S) (fun h => hi.not_gt h.1) _).symm)
    rcases h'.lt_or_gt with hd|hd
    · exact (continuousAt_const (y := (1:ℝ))).congr
        (((eventually_gt_nhds ha).and (eventually_lt_nhds hd)).mono
          fun i hi => (indicator_of_mem (s := S) hi (1 : ℝ → ℝ)).symm)
    exact (continuousAt_const (y := (0:ℝ))).congr ((eventually_gt_nhds hd).mono
      fun i hi => (indicator_of_notMem (s := S) (fun h => hi.not_gt h.2) _).symm)
  have hs : MeasurableSet S := measurableSet_Ioo
  have ht := h.uniform (S.indicator 1) (measurable_const.indicator hs) 1 (by
    intro z
    rw [indicator_apply]
    split <;> simp) hc
  rw [integral_indicator_one hs,phase,measureReal_restrict_apply hs,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo hl hr),volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hv.le)] at ht
  exact ht.congr fun N => by simp [S,together,indicator_apply]

theorem unit {q : ℝ} (h : 1 < q) (h' : q < 2) :
    log q/log 2 ∈ Ioo (0:ℝ) 1 ∧ (2:ℝ)^(log q/log 2) = q := by
  refine ⟨⟨div_pos (log_pos h) BianchiIX.log_two_pos,
    (div_lt_one BianchiIX.log_two_pos).mpr (log_lt_log (zero_lt_one.trans h) h')⟩,?_⟩
  rw [rpow_def_of_pos two_pos,mul_div_cancel₀ _ BianchiIX.log_two_pos.ne',exp_log (zero_lt_one.trans h)]

theorem widths (h : Marginal b) {η : ℝ} (he : η ∈ Ioo (0:ℝ) 1) :
    frequencyAtLeast (fun i => b.share i < η) (log (1+9*η/16)/log 2) ∧
    frequencyAtLeast (fun i => 1-η < b.share i) (1-log (2-η^5)/log 2) := by
  obtain ⟨hu,hq⟩ := unit (q := 1+9*η/16) (by linarith only [he.1]) (by linarith only [he.2])
  obtain ⟨hv,hr⟩ := unit (q := 2-η^5)
    (by linarith only [pow_lt_one₀ he.1.le he.2 (by decide : 5 ≠ 0)])
    (by linarith only [pow_pos he.1 5])
  have hh := ranks h le_rfl hu.2.le hu.1
  rw [sub_zero] at hh
  constructor
  · refine lower_density ?_ hh
    filter_upwards [b.window] with i hi hit
    have hq' := (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hit.2).trans_eq hq
    rw [b.share_eq]
    linarith only [hi.maximum,hq']
  refine lower_density ?_ (ranks h hv.1.le le_rfl hv.2)
  filter_upwards [b.window] with i hi hit
  have hq' := hr.symm.trans_lt (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hit.1)
  rw [b.share_eq,sub_lt_sub_iff_left]
  exact lt_of_not_ge fun hn => (pow_le_pow_left₀ he.1.le hn 5).not_gt
    (by linarith only [hi.long,hq'])

theorem frequencyAtLeast.often {P : ℕ → Prop} {c : ℝ} (h : frequencyAtLeast P c) (hc : 0 < c) :
    ∃ᶠ i in atTop, P i := by
  by_contra! hn
  have he := hn.mono fun _ hi => iff_false_intro hi
  have ht : Tendsto (together (fun _ => False) (fun _ => False)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.congr fun _ => by simp [together]
  obtain ⟨i,h₁,h₂⟩ := ((replace_together he he ht).eventually_lt_const
    (half_pos hc) |>.and (h _ (half_lt_self hc))).exists
  exact h₁.not_gt h₂

theorem extremes (h : Marginal b) :
    liminf b.share atTop = 0 ∧ limsup b.share atTop = 1 := by
  have hu : ∀ᶠ i in atTop, b.share i ≤ 1 := .of_forall fun i => by
    rw [b.share_eq]
    exact sub_le_self _ (one_div_pos.mpr (zero_lt_one.trans (b.compression_gt i))).le
  have hl : ∀ᶠ i in atTop, 0 ≤ b.share i := .of_forall fun i =>
    (div_pos (sub_pos.mpr (b.in_advance i).1) (sub_pos.mpr (b.lead_in i).2)).le
  have ha := isBoundedUnder_of_eventually_le hu
  have hb := isBoundedUnder_of_eventually_ge hl
  have he {η : ℝ} (ht : η ∈ Ioo (0:ℝ) 1) :
      liminf b.share atTop ≤ η ∧ 1-η ≤ limsup b.share atTop := by
    have hp := (widths h ht).1.often (div_pos (log_pos (by linarith only [ht.1]))
      BianchiIX.log_two_pos)
    have hh := (widths h ht).2.often (sub_pos.mpr ((div_lt_one BianchiIX.log_two_pos).mpr
      (log_lt_log (by linarith only [pow_lt_one₀ ht.1.le ht.2 (by decide : 5 ≠ 0)])
        (by linarith only [pow_pos ht.1 5]))))
    exact ⟨liminf_le_of_frequently_le (hp.mono fun _ hi => hi.le) hb,
      le_limsup_of_frequently_le (hh.mono fun _ hi => hi.le) ha⟩
  refine ⟨le_antisymm ?_ (le_liminf_of_le ha.isCoboundedUnder_ge hl),
    le_antisymm (limsup_le_of_le hb.isCoboundedUnder_le hu) ?_⟩
  · by_contra! hn
    obtain ⟨η,hη,hη'⟩ := exists_between (lt_min hn zero_lt_one)
    exact (he ⟨hη,lt_of_lt_of_le hη' (min_le_right ..)⟩).1.not_gt
      (lt_of_lt_of_le hη' (min_le_left ..))
  by_contra! hn
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min (sub_pos.mpr hn) zero_lt_one)
  linarith only [(he ⟨hη,lt_of_lt_of_le hη' (min_le_right ..)⟩).2,
    lt_of_lt_of_le hη' (min_le_left ..)]

end Span

end
end Tidal.Letter
