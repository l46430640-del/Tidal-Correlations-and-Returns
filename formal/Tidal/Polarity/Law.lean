import Tidal.Polarity.Samples

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
open Shadow Timing
variable {a : Train} {J : ℕ → ℕ} {C t u v : ℝ} {m : ℕ}

variable {N : ℝ → ℕ} {P Q : ℕ → Prop} {d : ℝ}

def frequencyAt (N : ℝ → ℕ) (b c : Bool) (P : ℕ → Prop) (d : ℝ) :=
  Tendsto (fun s => events b c P (N s)/s) atTop (𝓝 d)

def Law (a : Train) (N : ℝ → ℕ) :=
  ∀ b c : Bool, ∀ u, 1 ≤ u → frequencyAt N b c (fun i => q a.r i < u) (half u)

theorem clock_law (hc : Chain a x J C) (hx : Typical x) {w : Stream J}
    (hn : Trim.Rate w.complete) (he : Tendsto w.era atTop atTop) : Law a (stopAt w) := by
  intro b c u hu
  unfold frequencyAt
  rw [events_lt]
  exact ideal_clock hc hx b c hn he hu

theorem frequencyAt.lower (h : frequencyAt N b c P d) (hp : ∀ᶠ i in atTop, P i → Q i)
    {t : ℝ} (ht : t < d) : ∀ᶠ s in atTop, t < events b c Q (N s)/s := by
  obtain ⟨K,hk⟩ := eventually_subset b c hp
  unfold frequencyAt at h
  have hh := h.sub (tendsto_id.const_div_atTop K)
  rw [sub_zero] at hh
  filter_upwards [hh.eventually_const_lt ht,eventually_gt_atTop 0] with s hs hv
  rw [id,← sub_div] at hs
  exact hs.trans_le (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (hk _)) hv.le)

theorem frequencyAt.upper (h : frequencyAt N b c P d) (hp : ∀ᶠ i in atTop, Q i → P i)
    {t : ℝ} (ht : d < t) : ∀ᶠ s in atTop, events b c Q (N s)/s < t := by
  obtain ⟨K,hk⟩ := eventually_subset b c hp
  unfold frequencyAt at h
  have hh := h.add (tendsto_id.const_div_atTop K)
  rw [add_zero] at hh
  filter_upwards [hh.eventually_lt_const ht,eventually_gt_atTop 0] with s hs hv
  rw [id,← add_div] at hs
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hk _) hv.le) hs

theorem frequencyAt.squeeze (hl : frequencyAt N b c P d) (hu : frequencyAt N b c Q d)
    {R : ℕ → Prop} (hr : ∀ᶠ i in atTop, P i → R i) (hs : ∀ᶠ i in atTop, R i → Q i) :
    frequencyAt N b c R d :=
  tendsto_order.mpr ⟨fun _ => hl.lower hr,fun _ => hu.upper hs⟩

theorem frequencyAt.diff {e : ℝ} (hp : frequencyAt N b c P d)
    (hq : frequencyAt N b c Q e) (h : ∀ i, Q i → P i) :
    frequencyAt N b c (fun i => P i ∧ ¬Q i) (d-e) := by
  unfold frequencyAt at *
  exact (hp.sub hq).congr fun s => by rw [subtract_events b c h,sub_div]

theorem half_cont (hu : 1 ≤ u) : ContinuousAt half u := by
  have : u ≠ 0 := (zero_lt_one.trans_le hu).ne'
  exact (continuousAt_const.mul (continuousAt_log this)).div_const _

theorem Law.read (h : Law a N) (b c : Bool) (hu : 1 ≤ u) (hp : Below a P u) :
    frequencyAt N b c P (half u) := by
  refine tendsto_order.mpr ⟨fun t ht => ?_,fun t ht => ?_⟩
  · rcases hu.eq_or_lt with he|he
    · rw [← he,half,log_one,mul_zero,zero_div] at ht
      filter_upwards [eventually_gt_atTop 0] with s hs
      exact ht.trans_le (div_nonneg (positive_events ..) hs.le)
    obtain ⟨v,hv,hv',hvt⟩ := ((show ∀ᶠ v in 𝓝[<] u, v < u from self_mem_nhdsWithin).and
      (((eventually_gt_nhds he).and ((half_cont hu).tendsto.eventually_const_lt ht)).filter_mono
        nhdsWithin_le_nhds)).exists
    exact (h b c v hv'.le).lower (hp.lower v hv'.le hv) hvt
  obtain ⟨v,hv,hvt⟩ := ((show ∀ᶠ v in 𝓝[>] u, u < v from self_mem_nhdsWithin).and
    (((half_cont hu).tendsto.eventually_lt_const ht).filter_mono nhdsWithin_le_nhds)).exists
  exact (h b c v (hu.trans hv.le)).upper (hp.upper v hv) hvt

end
end Tidal.Polarity
