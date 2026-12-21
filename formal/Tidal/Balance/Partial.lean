import Tidal.Balance.Shape
import Tidal.Balance.Sides

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (threshold)
open Subsequence (firstYes)

variable {p d q z x r b : ℝ} {f : ℝ → ℝ} {A B S : Set ℝ}

/-- If a cut passes through the first admissible digit with a second
one, its displacement is paid for by precisely that missing digit. -/
private theorem crossing (hc : Side p d q z f) (hr : 0 < r)
    (hb : b = 1/r-(3+p)) (hb' : 0 ≤ b)
    (hx : x ∈ J) (ht : x < median) :
    d*lift (clipped p r) x + z*(Iio b).indicator flat x ≤
      (q+r)*lift f x + z*b := by
  obtain ⟨hp,hd,_,hz,hf⟩ := hc.basic
  have hi := hc.below hx ht
  have hh : start x = 3+x := by norm_num [start,firstYes,ht.le]
  have hm : 0 < 3+p := by linarith [hp.1]
  have hm' : 0 < 3+p+b := by linarith
  have he : r = 1/(3+p+b) := by rw [hb,add_sub_cancel,one_div_one_div]
  have hg : 1/(3+p)-r ≤ b/(3+p)^2 := by
    rw [he]
    field_simp
    nlinarith
  have hu : (1/(3+p)-r)*lift f x ≤ z*b := by
    refine (mul_le_mul_of_nonneg_right hg (hf.lift.pos _ hx)).trans
      ((mul_le_mul_of_nonneg_left hi.2.1 (by positivity : 0 ≤ b/(3+p)^2)).trans_eq ?_)
    field_simp
  obtain ⟨k,hk,_,he'⟩ := clip_index hp hx hr
  rw [he']
  have hs : 2 ≤ start x+p := by linarith [hx.1,hp.1]
  by_cases hl : x < b
  · rw [indicator_of_mem (show x ∈ Iio b from hl),flat,mul_one]
    have hv : 1 ≤ k := by
      by_contra! hn
      rw [show k=0 by omega,Nat.cast_zero,add_zero,he] at hk
      exact (one_div_le_one_div_of_le (by linarith) (by linarith)).not_gt hk
    have hg' := squares_anti (by linarith : 1 ≤ start x+p+1)
      (show start x+p+1 ≤ start x+p+k by gcongr; exact_mod_cast hv)
    linarith only [hi.1,hi.2.2,hu,mul_le_mul_of_nonneg_left hg' hd.le,
      congrArg (d*·) (squares_next hs)]
  rw [indicator_of_notMem (show x ∉ Iio b from hl),mul_zero]
  have hg' := squares_anti (by linarith : 1 ≤ start x+p)
    (le_add_of_nonneg_right (Nat.cast_nonneg k))
  linarith only [hi.1,hu,mul_le_mul_of_nonneg_left hg' hd.le]

theorem Side.partial (hc : Side p d q z f) (hr : 0 < r) :
    ∃ b ∈ Icc (0:ℝ) median, ∀ x ∈ J, x ≠ median →
      d*lift (clipped p r) x + z*(Iio b).indicator flat x ≤
        (q+r)*lift f x + z*b*(color true).indicator flat x := by
  let t := 1/r-(3+p)
  let b := if t ∈ Icc (0:ℝ) median then t else 0
  have hb : b ∈ Icc (0:ℝ) median := by
    unfold b
    split
    · assumption
    exact ⟨le_rfl,Fluctuation.mark.1.le⟩
  refine ⟨b,hb,fun x hx hn => ?_⟩
  obtain ⟨hp,_,_,_,hf⟩ := hc.basic
  obtain ⟨k,hk,_,he⟩ := clip_index hp hx hr
  have hl (hh : k ≠ 0) : d*lift (clipped p r) x ≤ (q+r)*lift f x := by
    rw [he]
    exact hc.later hx (by gcongr; exact_mod_cast (show 1 ≤ k by omega)) hk
  rcases lt_or_gt_of_ne hn with ht|ht
  · have ht' : x ∈ color true := decide_eq_true ht
    rw [indicator_of_mem ht',flat,mul_one]
    by_cases h : t ∈ Icc (0:ℝ) median
    · exact crossing hc hr (if_pos h : b = t) hb.1 hx ht
    rw [show b = 0 from if_neg h,indicator_of_notMem (show x ∉ Iio (0:ℝ) from hx.1.not_gt)]
    simp only [mul_zero,add_zero]
    by_cases hk' : k = 0
    · rw [hk',Nat.cast_zero,add_zero] at he hk
      have hv := one_div_lt_one_div_of_lt (one_div_pos.mpr (by linarith [hp.1,(start_range hx).1])) hk
      rw [one_div_one_div] at hv
      have hs : start x = 3+x := by norm_num [start,firstYes,ht.le]
      have hn' : t < 0 := lt_of_not_ge fun hh =>
        h ⟨hh,by unfold t; linarith⟩
      have hg : 1/(3+p) ≤ r := by
        unfold t at hn'
        have := one_div_le_one_div_of_le (by positivity : 0 < 1/r) (by linarith : 1/r ≤ 3+p)
        rwa [one_div_one_div] at this
      rw [he]
      exact (hc.below hx ht).1.trans (mul_le_mul_of_nonneg_right
        (add_le_add_right hg _) (hf.lift.pos _ hx))
    exact hl hk'
  rw [indicator_of_notMem (show x ∉ Iio b from (hb.2.trans ht.le).not_gt),
    indicator_of_notMem (show x ∉ color true from fun h => ht.not_gt (of_decide_eq_true h))]
  simp only [mul_zero,add_zero]
  by_cases hk' : k = 0
  · rw [hk',Nat.cast_zero,add_zero] at he hk
    rw [he]
    exact hc.above hx ht hk
  exact hl hk'

private theorem integrate (hc : Side p d q z f) (_hA : MeasurableSet A)
    (hr : 0 < r) (hB : MeasurableSet B) (he : A ∩ color true = prepend true B) :
    d*load (lift (clipped p r)) A ≤ (q+r)*load (lift f) A := by
  obtain ⟨b,hb,h⟩ := hc.partial hr
  obtain ⟨hp,_,_,hz,hf⟩ := hc.basic
  have h1 := (clip_law hp r).lift.int.const_mul d
  have h2 := ((flat_law.int.indicator (measurableSet_Iio (a := b))).const_mul z)
  have h3 := hf.lift.int.const_mul (q+r)
  have h4 := ((flat_law.int.indicator (color_meas true)).const_mul (z*b))
  have hu := integral_mono_ae (μ := phase.restrict A) (h1.add h2).integrableOn
    (h3.add h4).integrableOn (ae_restrict_of_ae (show ∀ᵐ x ∂phase, _ by
      filter_upwards [inside,off 0 median] with x hx hn
      exact h x hx hn))
  simp only [Pi.add_apply] at hu
  rw [integral_add h1.integrableOn h2.integrableOn,integral_add h3.integrableOn h4.integrableOn,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    setIntegral_indicator measurableSet_Iio,setIntegral_indicator (color_meas true),he] at hu
  have hd : b*phase.real (prepend true B) ≤ phase.real (A ∩ Iio b) := by
    refine (dispersed hB hb.1 hb.2).trans (measureReal_mono ?_)
    rw [← he]
    exact fun _ ht => ⟨ht.1.1,ht.2⟩
  rw [← load_flat,← load_flat] at hd
  unfold load at hd ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left hd hz.le]

theorem Side.bound (hc : Side p d q z f) (hs : Shape S) (hr : 0 < r) :
    d*load (ray p) (S ∩ slice p r) ≤ (q+r)*load f S := by
  obtain ⟨A,B,ha,hb,rfl,he⟩ := hs
  rw [clip_load hc.basic.1 ha,transfer hc.basic.2.2.2.2 ha]
  exact integrate hc ha hr hb he

end
end Tidal.Balance
