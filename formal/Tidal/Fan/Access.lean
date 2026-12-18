import Tidal.Streak.Approach

open Set Filter Topology Real
namespace Tidal.Fan
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near Sign side)

variable {H E : Set ℝ} {f : ℝ → ℝ} {L r l x y σ : ℝ}

/-- Every fixed relative subinterval near zero meets H, uniformly
over the location of the interval. -/
theorem net (h : RightFull H) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ Icc 0 (A*r), ∃ ε ∈ H, ε ∈ Ioo u (u+B*r) := by
  have hp := add_pos ha hb
  have ht : Tendsto (fun r => (A+B)*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.const_mul (A+B),?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hp (show 0 < r from hr)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (h.eventually_lt_const
    (div_pos hb hp))] with r hr he u hu
  have hr' : 0 < r := hr
  by_contra! hd
  have hs : Ioo u (u+B*r) ⊆ Ioo 0 ((A+B)*r) ∩ Hᶜ := fun ε hε =>
    ⟨⟨hu.1.trans_lt hε.1,by linarith only [hε.2,hu.2]⟩,fun hv => hd _ hv hε⟩
  have hm := measureReal_mono (μ := volume) hs
    (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_left))
  rw [Real.volume_real_Ioo,add_sub_cancel_left,max_eq_left (by positivity),measureReal_def] at hm
  rw [div_lt_iff₀ (mul_pos hp hr'),← mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
  exact he.not_ge hm

/-- A Lipschitz extension cannot return to the base value near a
one-sided density point, even in the gaps of the domain. -/
theorem away {F : ℝ → ℝ} (hL : 0 < L) (hd : RightFull H)
    (hg : LipschitzWith L.toNNReal F)
    (hi : ∀ ε ∈ H, ε ≤ L*|F (l+ε)-F l|) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t < 2*L*|F (l+t)-F l| := by
  let B := 1/(2*L*L)
  have hb : 0 < B := by unfold B; positivity
  filter_upwards [net hd zero_lt_one hb,self_mem_nhdsWithin] with t h ht
  have ht' : 0 < t := ht
  obtain ⟨ε,hε,h'⟩ := h t ⟨ht'.le,by simp⟩
  have ha := hg.dist_le_mul (l+ε) (l+t)
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hL.le,add_sub_add_left_eq_sub,
    abs_of_pos (sub_pos.mpr h'.1)] at ha
  have hv : 2*L*|F (l+ε)-F (l+t)| < t := by
    have hm : L*(B*t) = t/(2*L) := by unfold B; field_simp
    rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < 2*L),← hm]
    exact ha.trans_lt (mul_lt_mul_of_pos_left (by linarith [h'.2]) hL)
  linarith only [hi _ hε,h'.1,hv,mul_le_mul_of_nonneg_left
    (abs_sub_le (F (l+ε)) (F (l+t)) (F l)) hL.le]

theorem directed {F : ℝ → ℝ} (hf : Continuous F)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), F l ≠ F (l+t)) :
    ∃ σ, Sign σ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ*(F (l+t)-F l) := by
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨u,hu⟩ := exists_between (show 0 < d from hd)
  have hc : ContinuousOn (fun t => F (l+t)) (Ioo 0 d) :=
    (hf.comp (continuous_const.add continuous_id)).continuousOn
  have he {a b : ℝ} (ha : a ∈ Ioo 0 d) (hb : b ∈ Ioo 0 d)
      (hl : F (l+a) ≤ F l) (hr : F l ≤ F (l+b)) : False := by
    obtain ⟨t,ht,ht'⟩ := isPreconnected_Ioo.intermediate_value ha hb hc ⟨hl,hr⟩
    exact hh ht ht'.symm
  have ht : Ioo 0 d ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hd
  rcases le_total (F l) (F (l+u)) with ha|ha
  · refine ⟨1,.inl rfl,?_⟩
    filter_upwards [ht] with t h'
    rw [one_mul,sub_pos]
    exact lt_of_not_ge fun ht => he h' hu ht ha
  refine ⟨-1,.inr rfl,?_⟩
  filter_upwards [ht] with t h'
  rw [neg_one_mul,neg_sub,sub_pos]
  exact lt_of_not_ge fun ht => he hu h' ha ht

/-- A target at distance at most r in the available direction has a
whole interval of steps that reach it to any fixed relative accuracy.
Neither differentiability nor an interval of admissible base rates is needed. -/
def Access (E : Set ℝ) (f : ℝ → ℝ) (l σ : ℝ) :=
  ∀ η > 0, ∃ A > 0, ∃ B > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z,
    σ*(z-f l) ∈ Icc 0 r → ∃ t ∈ Icc 0 (A*r),
      ∀ ε ∈ Ioo t (t+B*r), l+ε ∈ E → |f (l+ε)-z| < η*r

theorem access (h : Echo.Uniform E f) (hl : l ∈ E) (hd : RightFull H)
    (ht : ∀ ε ∈ H, l+ε ∈ E) :
    ∃ σ, Sign σ ∧ (∀ᶠ ε in 𝓝[>] (0:ℝ), l+ε ∈ E → 0 < σ*(f (l+ε)-f l)) ∧
      Access E f l σ := by
  obtain ⟨K,_,hk⟩ := h.comparison
  let L := exp K
  have hL : 0 < L := exp_pos K
  have hf : LipschitzOnWith L.toNNReal f E := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hL.le]
    exact (hk _ ha _ hb).2
  obtain ⟨F,hF,hg⟩ := hf.extend_real
  have ha := away (l := l) hL hd hF fun ε hε => by
    rw [← hg (ht _ hε),← hg hl]
    have hu := (hk _ (ht _ hε) _ hl).1
    rw [add_sub_cancel_left] at hu
    exact (le_abs_self _).trans hu
  obtain ⟨σ,hs,ho⟩ := directed (l := l) hF.continuous (by
    filter_upwards [self_mem_nhdsWithin,ha] with t ht hv he
    rw [he,sub_self,abs_zero,mul_zero] at hv
    exact (show 0 < t from ht).asymm hv)
  refine ⟨σ,hs,ho.mono fun t hh he => by rwa [hg he,hg hl],fun η hη => ?_⟩
  have hp := mul_pos two_pos hL
  have hu : Tendsto (fun r => 2*L*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hh.const_mul (2*L)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hp hr
  let G := fun t => σ*(F (l+t)-F l)
  have hm : Continuous G := continuous_const.mul
    ((hF.continuous.comp (continuous_const.add continuous_id)).sub continuous_const)
  refine ⟨2*L,hp,η/L,div_pos hη hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,hu.eventually ha,hu.eventually ho] with r hr hv ho z hz
  have hd : G (2*L*r) = |F (l+2*L*r)-F l| := by
    unfold G
    rcases hs with rfl|rfl
    · rw [one_mul,abs_of_pos (by linarith)]
    rw [neg_one_mul,abs_of_neg (by linarith)]
  have he := lt_of_mul_lt_mul_left hv hp.le
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc (mul_pos hp (show 0 < r from hr)).le hm.continuousOn
    (show σ*(z-F l) ∈ Icc (G 0) (G (2*L*r)) from by
      rw [hg hl] at hz
      rw [hd,show G 0 = 0 by simp [G]]
      exact ⟨hz.1,hz.2.trans he.le⟩)
  have he' : F (l+u) = z := by
    change σ*(F (l+u)-F l) = _ at heq
    rcases hs with rfl|rfl <;> linarith
  refine ⟨u,hu,fun ε hε ht => ?_⟩
  have hw := hF.dist_le_mul (l+ε) (l+u)
  rw [Real.dist_eq,Real.dist_eq,← hg ht,he',Real.coe_toNNReal _ hL.le,
    add_sub_add_left_eq_sub,abs_of_pos (sub_pos.mpr hε.1)] at hw
  refine hw.trans_lt ?_
  rw [← lt_div_iff₀' hL]
  linarith only [hε.2,show η/L*r = η*r/L by ring]

theorem Access.aim (ha : Access E f l σ) (hd : RightFull H) (ht : ∀ ε ∈ H, l+ε ∈ E)
    {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z, σ*(z-f l) ∈ Icc 0 r →
      ∃ ε ∈ H, ε ∈ Ioo 0 (R*r) ∧ |f (l+ε)-z| < η*r := by
  obtain ⟨A,hA,B,hB,hr⟩ := ha _ hη
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [hr,net hd hA hB] with r hr h z hz
  obtain ⟨t,ht',hv⟩ := hr z hz
  obtain ⟨ε,hε,he⟩ := h _ ht'
  exact ⟨ε,hε,⟨ht'.1.trans_lt he.1,by linarith only [he.2,ht'.2]⟩,hv _ he (ht _ hε)⟩

end
end Tidal.Fan
