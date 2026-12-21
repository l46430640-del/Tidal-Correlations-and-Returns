import Tidal.Trim.Single

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Trim
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real Deviation Watch Crossover
open scoped Classical
variable {x : ℝ} {j k : ℕ} {n : ℝ → ℕ} {F : ℝ → ℝ}

/-- Immediately before a new largest digit, the untrimmed sum
is the next trimmed sum. Bounded digits allow a bounded error. -/
theorem preceding (x : ℝ) :
    ∃ K : ℝ, ∃ᶠ i in atTop, raw x i ≤ rest x (i+1)+K := by
  by_cases h : ∃ᶠ i in atTop, peak x i ≤ digit x i
  · refine ⟨0,h.mono fun i hi => ?_⟩
    rw [rest,peak,max_eq_right hi,raw_succ,add_sub_cancel_right,add_zero]
  simp only [Filter.Frequently,not_not] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have he (i : ℕ) (hi : N ≤ i) : peak x i = peak x N := by
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [peak,max_eq_left (not_le.mp (hN _ hi)).le,ih]
  refine ⟨peak x N,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  rw [rest,he _ (hi.trans (Nat.le_succ _)),sub_add_cancel]
  exact raw_mono _ (Nat.le_succ i)

def Stable (x : ℝ) := Tendsto (fun i => rest x i/normFactor i) atTop (𝓝 density)

theorem transfer {b : ℝ} (hb : 0 < b) :
    let t := fun i : ℕ => ((i+1:ℕ):ℝ)/b
    Tendsto t atTop atTop ∧
      Tendsto (fun i => normFactor (i+1)/scale (t i)) atTop (𝓝 b) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have he := ht.atTop_div_const hb
  refine ⟨he,(rescale (f := fun i : ℕ => ((i+1:ℕ):ℝ)) hb he ?_).2⟩
  refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
  change b = ((i+1:ℕ):ℝ)/(((i+1:ℕ):ℝ)/b)
  field_simp

/-- The trimmed law alone determines the exact lower limit at
every cutoff with the correct era rate, even nonmonotone ones. -/
theorem Stable.lower (hsum : Stable x) (hf : Counts x F) :
    (∀ c < strength, ∀ᶠ s in atTop, c < F s/scale s) ∧
    (∀ c > strength, ∃ᶠ s in atTop, F s/scale s < c) := by
  obtain ⟨n,H,hn,hf⟩ := hf
  constructor
  · intro c hc
    have hl := (hn.normal (F := rest x) hsum).sub (scale_top.const_div_atTop H)
    rw [sub_zero] at hl
    filter_upwards [hl.eventually_const_lt hc,hf,eventually_gt_atTop 1] with s hs ht hu
    rw [← sub_div] at hs
    exact hs.trans_le (div_le_div_of_nonneg_right
      ((sub_le_sub (show rest x (n s) ≤ raw x (n s) by
        exact sub_le_self _ (Nat.cast_nonneg _)) (le_refl H)).trans ht.1) (scale_pos hu).le)
  intro c hc
  have hd : density * (1/h) = strength := by
    have := log_two_pos
    unfold density h strength
    field_simp
  change strength < c at hc
  rw [← hd,mul_comm,← lt_div_iff₀ density_pos] at hc
  obtain ⟨b,hb,hu⟩ := exists_between hc
  have hp := (div_pos one_pos hpos).trans hb
  let t := fun i : ℕ => ((i+1:ℕ):ℝ)/b
  obtain ⟨ht,he⟩ := transfer hp
  obtain ⟨K,hK⟩ := preceding x
  have hr := ((hsum.comp (tendsto_add_atTop_nat 1)).mul he).add
    ((scale_top.comp ht).const_div_atTop (K+H))
  rw [add_zero] at hr
  apply ht.frequently
  apply hK.mp
  filter_upwards [ht.eventually hf,ht.eventually (hn.succ.eventually_lt_const hb),
    ht.eventually (eventually_gt_atTop 1),hr.eventually_lt_const
      (by rw [mul_comm]; exact (lt_div_iff₀ density_pos).mp hu),eventually_gt_atTop 0]
    with i hi hn' hl ht' hi' hK'
  have hle : n (t i)+1 ≤ i := by
    have hh := (div_lt_iff₀ (show 0 < t i by unfold t; positivity)).mp hn'
    change ((n (t i)+1:ℕ):ℝ) < b*(((i+1:ℕ):ℝ)/b) at hh
    rw [mul_div_cancel₀ _ hp.ne'] at hh
    exact Nat.lt_succ_iff.mp (show n (t i)+1 < i+1 by exact_mod_cast hh)
  change rest x (i+1)/normFactor (i+1)*(normFactor (i+1)/scale (t i)) +
    (K+H)/scale (t i) < c at ht'
  rw [div_mul_div_cancel₀ (nLarge (by omega : 1 < i+1)).ne',← add_div] at ht'
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (hi.2.trans (by linarith only [raw_mono x hle,hK'])) (scale_pos hl).le) ht'

theorem Individual.stable (hx : Individual x) : Stable x := hx.choose_spec.restFst

theorem Individual.unbounded (hx : Individual x) : Unlimited x := hx.choose_spec.fst

end
end Tidal.Trim
