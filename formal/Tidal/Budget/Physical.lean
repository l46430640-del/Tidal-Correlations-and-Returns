import Tidal.Budget.Pieces
import Tidal.Budget.Protocol

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX Entropy Deviation Crossover Letter
open Echo (splitAt)
open Watch (time)

private theorem early {x m K c : ℝ} {n : ℕ} (h : Alert.Clock x m K n)
    (hc : 0 < c) (hm : (2*c+6)*K*log m ≤ m) :
    2*log m+2*stride c m ≤ n := by
  have hk := h.positive
  have hl := h.large
  have hp : 0 < K := zero_lt_one.trans_le hk
  have ht : time x n ≤ K*(n+log 2) := by
    simpa [time,Q,gaussDenoms,size] using h.calm 0 n
  have hr : (stride c m:ℝ) < c*log m+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hc.le (zero_le_one.trans hl))
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht,hm,(abs_le.mp h.at_mark).1,mul_lt_mul_of_pos_left hr hp,
    le_mul_of_one_le_right hp.le hl,mul_le_mul_of_nonneg_left Entropy.log_bounds.2 hp.le]

/-- The common range where the samples are calibrated contains the
last possible decision for every fixed warning time. -/
theorem ruler_range {A d C B η x y ε K : ℝ} (h : Alert.Ruler A C d B η x y ε K)
    (hk : 8*K*log (m ε) ≤ m ε) (hm : 5 ≤ m ε) :
    2*log (m ε)+log (m ε) ≤ joint x y ∧ ∀ a ≤ splitAt x y, size a ≤ 6*m ε := by
  have hu : (2*1+6)*K*log (m ε) ≤ m ε := by linarith only [hk]
  have hd := le_min (early h.bits one_pos hu) (early h.digits one_pos hu)
  have he : log (m ε) ≤ stride 1 (m ε) := by unfold stride; rw [one_mul]; exact Nat.le_ceil _
  constructor
  · rw [joint,Nat.cast_min]
    linarith only [hd,he,h.digits.large]
  intro a ha
  have h₁ := Echo.gain x (Nat.zero_le (splitAt x y))
  rw [show time x 0 = 0 by simp [time,Q,gaussDenoms],Nat.cast_zero] at h₁
  have h₂ : (a:ℝ) ≤ splitAt x y := Nat.cast_le.mpr ha
  unfold size
  linarith only [h₁,h₂,hm,hk,(abs_le.mp h.digits.at_mark).2,Entropy.log_bounds.2,
    mul_le_mul_of_nonneg_left Entropy.log_bounds.1 (Nat.cast_nonneg (α := ℝ) (splitAt x y))]

variable {δ d C σ l t : ℝ} {u : Flux.Base} {D U : Set ℝ}

/-- The scale, cadence and lead may be chosen after the amplitude.
Only the bills of the last possible rounds enter. -/
theorem Piece.guarded (h : Piece (Selection.record u l)
    (fun ε => Selection.record u (l+ε)) U) (hU : U ⊆ D)
    (f : Family δ d C σ l t u D) {η : ℝ} (B : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[U] 0, let x := Selection.record u l
      let y := phases u l D ε
      ∀ c > 0, ∀ w W : ℕ, stride c (m ε) ≤ w → (W:ℝ) ∈ Icc 1 (log (m ε)) →
        w ≤ W → (∀ a ≤ joint x y, joint x y < a+w+stride c (m ε) →
          bill (levy (m ε) W) (fun i => Subsequence.letter x (a+i)) (gap x y-a) ≤ levy (m ε) W*W) →
        ∀ p, reading (m ε) W ≤ p*log (m ε) → p*log (m ε) ≤ m ε →
          ∃ T, Protocol (u 0) C (Data.margin d) B η x y ε p c T ∧
            probe x (m ε) p c T+w ≤ joint x y ∧
            joint x y < probe x (m ε) p c T+w+stride c (m ε) := by
  obtain ⟨S,hx,hy,hh₁⟩ := h
  have z := f.selection.law
  have hu := nhdsWithin_mono 0 hU
  have hm := m_top.mono_left (nhdsWithin_mono 0 (hU.trans z.positive))
  obtain ⟨K,hK,hb⟩ := Alert.ruler f hη B
  obtain ⟨L,hL,hl⟩ := f.scales
  obtain ⟨_,_,hf⟩ := z.locate
  filter_upwards [self_mem_nhdsWithin,hb.filter_mono hu,hf.filter_mono hu,
    hm.eventually (hh₁.buffer (L+5)),hm.eventually (eventually_ge_atTop (L+5)),
    hm.eventually (Selection.log_dominated 1 (8*K)),
    (tendsto_log_atTop.comp hm).eventually (eventually_ge_atTop (L+5))]
    with ε he hr hf hc' hm' hk hh x y c hc w W hw hW hq hbill p hp hp'
  rw [pow_one] at hk
  have heq : Selection.record u (l+ε) = y := by simp [y,phases,step,hU he]
  have ax := z.base.typical.1
  have ay' : Point y := by
    obtain ⟨_,hu,_,hy⟩ := z.toShared.control
    exact hu.point _ (hy ε (hU he))
  have hs := hl ε (hU he)
  have hn := sub_ne_zero.mp (abs_pos.mp ((exp_pos _).trans_le hs.1))
  have ht := (Alert.digit_clock ax ay' hn hs hm').1
  have hv := ruler_range hr hk (by linarith only [hm',hL])
  have hw' : (w:ℝ) ≤ log (m ε) := (Nat.cast_le.mpr hq).trans hW.2
  have hi : 2*log (m ε)+(w:ℝ) ≤ joint x y := (add_le_add_right hw' _).trans hv.1
  have guard (a) (ha : a ≤ joint x y) (hb : 2*log (m ε) ≤ a)
      (hd : joint x y < a+w+stride c (m ε)) :
      Buffer x y (p*log (m ε)) (L+5) a :=
    hc' W hW _ hp x hx y (heq ▸ hy ε he) ax ay' hr.agree hf.2.1 a ha hb (hv.2 a (ha.trans (min_le_right ..)))
      (hbill a ha hd)
  obtain ⟨T,hT,hb,hh'⟩ := schedule hc hL hh ax ay' hs hf.2.1 hr.agree ht hi hw guard
  obtain ⟨H,_,hH⟩ := hr.readings
  have hb' (i) (h : i ≤ T) : probe x (m ε) p c i ≤ joint x y :=
    (Nat.le_add_right ..).trans (hT.position h).2
  exact ⟨T,⟨hT,by linarith only [hp',hm',hL],fun i hi =>
    ⟨H,hH _ (hT.position hi).1 ((hb' i hi).trans (min_le_right ..))⟩,
    L+5,by linarith only [hL],guard _ (hb' _ le_rfl) (hT.position le_rfl).1 hh'⟩,hb,hh'⟩

/-- Charging each bit the maximum price recovers the bound by elapsed rounds. -/
theorem Piece.scheduled (h : Piece (Selection.record u l)
    (fun ε => Selection.record u (l+ε)) U) (hU : U ⊆ D)
    (f : Family δ d C σ l t u D) {η : ℝ} (B : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[U] 0, let x := Selection.record u l
      let y := phases u l D ε
      ∀ c > 0, ∀ w W : ℕ, stride c (m ε) ≤ w → (W:ℝ) ∈ Icc 1 (log (m ε)) →
        gap x y+w+stride c (m ε) ≤ joint x y+W+1 →
        ∀ p, reading (m ε) W ≤ p*log (m ε) → p*log (m ε) ≤ m ε →
          ∃ T, Protocol (u 0) C (Data.margin d) B η x y ε p c T ∧
            probe x (m ε) p c T+w ≤ joint x y ∧
            joint x y < probe x (m ε) p c T+w+stride c (m ε) := by
  filter_upwards [h.guarded hU f B hη] with ε he x y c hc w W hw hW hg
  have hi : 0 < stride c (m ε) := Nat.ceil_pos.mpr (mul_pos hc
    (zero_lt_one.trans_le (hW.1.trans hW.2)))
  have hv : joint x y ≤ gap x y := min_le_left ..
  apply he c hc w W hw hW (by omega)
  intro a ha hb
  unfold x y at hg
  exact (bill_le ..).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by omega)) (levy_pos ..).le)

/-- The exponent and stride may be tuned after the amplitude is given.
Either can vary arbitrarily subject to the displayed inequalities. -/
theorem Piece.protocol (h : Piece (Selection.record u l)
    (fun ε => Selection.record u (l+ε)) U) (hU : U ⊆ D)
    (f : Family δ d C σ l t u D) {η : ℝ} (B : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[U] 0, ∀ j, let r := Resolution.count j
      r ≤ log (m ε) →
      gap (Selection.record u l) (phases u l D ε) ≤
        splitAt (Selection.record u l) (phases u l D ε) + stride (1/r) (m ε) →
      ∀ p ≥ price r, p*log (m ε) ≤ m ε →
        ∃ T, Protocol (u 0) C (Data.margin d) B η
          (Selection.record u l) (phases u l D ε) ε p (1/r) T := by
  have hm := m_top.mono_left (nhdsWithin_mono 0 (hU.trans f.selection.law.positive))
  filter_upwards [h.scheduled hU f B hη,
    (tendsto_log_atTop.comp hm).eventually (eventually_ge_atTop 12)]
    with ε he hl j r hr hgap p hp hp'
  obtain ⟨hW,hb⟩ := sparse hl hr hp
  obtain ⟨T,ht,_⟩ := he (1/r) (one_div_pos.mpr (zero_lt_one.trans (Resolution.count_gt j)))
    (stride (1/r) (m ε)) (3*stride (1/r) (m ε)) le_rfl hW (by unfold joint; omega)
    p hb hp'
  exact ⟨T,ht⟩

end
end Tidal.Budget
