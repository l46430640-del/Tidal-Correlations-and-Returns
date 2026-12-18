import Tidal.Guess.Fill
import Tidal.Spelling.Portion

open Set Filter Topology Real MeasureTheory
namespace Tidal.Guess
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling
open Subsequence (letter)
open Echo (splitAt)

variable {S : Set ℝ} {u : ℕ → Bool} {a b : ℝ}

private theorem span (h : S.Nonempty) (hv : ∀ t ∈ S, a ≤ t ∧ t ≤ b) :
    phase.real S ≤ b-a := by
  obtain ⟨t,ht⟩ := h
  have hi : a ≤ b := (hv t ht).1.trans (hv t ht).2
  have he : phase S ≤ volume (Icc a b) :=
    (measure_mono (show S ⊆ Icc a b from fun _ h => hv _ h)).trans (Measure.restrict_apply_le ..)
  rw [Real.volume_Icc] at he
  exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hi) he

private theorem gap_area (hs : S ⊆ target u 1) (hu : u 0 = false) (hv : u 1 = true)
    (he : ∀ x ∈ S, x < 4/5) : phase.real S ≤ 0.18 := by
  have ha : phase S ≤ volume (Icc (0.414:ℝ) 0.5 ∪ Icc (0.707:ℝ) 0.8) := by
    refine le_trans (measure_mono_ae ?_) (Measure.restrict_apply_le ..)
    filter_upwards [point_ae] with x hx h
    obtain ⟨hl,hr⟩ := first_false one_pos hu (hs h)
    rcases le_or_gt x (1/2) with ht|ht
    · exact .inl ⟨by linarith [threshold.1.1],by linarith⟩
    have h₁ := first_branch hx hl ht
    have h₂ := first_true one_pos hv hr
    have h₃ := one_div_le_one_div_of_le (one_div_pos.mpr hx.1.1)
      (show 1/x ≤ 1+median by linarith)
    rw [one_div_one_div] at h₃
    exact .inr ⟨by linarith [threshold.2],by linarith [he x h]⟩
  have hb := ha.trans (measure_union_le ..)
  rw [Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hb
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (hb.trans (ENNReal.ofReal_le_ofReal (by norm_num)))

/-- If there is only one required one, the cut can pass through the
very last digit. Use the gap between the two branches of 01 instead. -/
theorem one_room (h : S.Nonempty) (hp : S ⊆ Ioo (0:ℝ) 1) (hs : S ⊆ target u 1)
    {T : Set ℝ} (ht : T ⊆ target u 1)
    (hm : phase S ≤ ENNReal.ofReal (2/3)*phase T)
    (hh : (∀ x ∈ S, 1/2 < x) → (∀ t ∈ T, 1/2 < t)) (up : Bool) :
    ∃ t ∈ S, phase S ≤ ENNReal.ofReal (1.197*room up (u 0) t*(2/3*peak 1)) := by
  let z := phase.real S
  have hd {r : ℝ} (hr : 0 ≤ r) (hv : phase T ≤ ENNReal.ofReal (r*peak 1)) :
      z ≤ 2/3*r*0.4143 := by
    have he := hm.trans (mul_le_mul_right hv _)
    rw [← ENNReal.ofReal_mul (by norm_num),first_peak] at he
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (he.trans (ENNReal.ofReal_le_ofReal ?_))
    linarith only [mul_le_mul_of_nonneg_left threshold.1.2 hr]
  have hv : z ≤ 0.277 := by
    have ht := hd (r := 1) zero_le_one (by
      simpa using (measure_mono ht).trans (length u 1))
    linarith
  by_contra! hf
  have high (x) (hx : x ∈ S) : 0.33*room up (u 0) x < z := by
    have he : 0 ≤ room up (u 0) x := by
      have hi := (hp hx)
      cases up <;> cases hj : u 0 <;> simp only [room,if_true,Bool.false_eq_true,if_false] <;>
        linarith [hi.1,hi.2,threshold.1.1,threshold.1.2]
    have ht := hf _ hx
    rw [← ENNReal.ofReal_toReal (measure_ne_top phase S)] at ht
    have hj : 1.197*room up (u 0) x*(2/3*peak 1) < z := lt_of_not_ge
      (fun h => ht.not_ge (ENNReal.ofReal_le_ofReal h))
    rw [first_peak] at hj
    linarith only [hj,he,mul_le_mul_of_nonneg_right threshold.1.1 he]
  cases hu : u 0
  · have hv' : z < 0.264 := by
      have he := hd (r := 947/1000) (by norm_num) ((measure_mono ht).trans
        (leading_zero one_pos hu).1)
      linarith
    cases up
    · have hi (x) (hx : x ∈ S) : x < 100*z/33 := by
        have hl := high _ hx
        simp [room,hu] at hl
        linarith
      have hl : z ≤ 100*z/33-median :=
        span h fun x hx => ⟨(first_false one_pos hu (hs hx)).1,(hi x hx).le⟩
      cases hj : u 1
      · have he := hd (r := 1/2) (by norm_num) ((measure_mono ht).trans
          ((leading_zero one_pos hu).2.2 hj))
        linarith [threshold.1.1]
      have he := gap_area hs hu hj (fun x hx => by linarith [hi x hx])
      change z ≤ _ at he
      linarith [threshold.1.1]
    have hi (x) (hx : x ∈ S) : 1+median-100*z/33 < x := by
      have hl := high _ hx
      simp [room,hu] at hl
      linarith
    have hl : z ≤ 1-(1+median-100*z/33) :=
      span h fun x hx => ⟨(hi x hx).le,(hp hx).2.le⟩
    have hu' := hh (fun x hx => by linarith [hi x hx,threshold.1.1])
    have he := hd (r := 732/1000) (by norm_num)
      ((measure_mono (show T ⊆ target u 1 ∩ Ioi (1/2) from
        fun x hx => ⟨ht hx,hu' x hx⟩)).trans (leading_zero one_pos hu).2.1)
    linarith [threshold.1.1]
  cases up
  · have hl : z ≤ 100*z/33-1+median-0 := by
      apply span h
      intro x hx
      have hr := high _ hx
      simp [room,hu] at hr
      exact ⟨(hp hx).1.le,by linarith⟩
    linarith [threshold.1.2]
  have hl : z ≤ median-(1-100*z/33) := by
    apply span h
    intro x hx
    have hr := high _ hx
    simp [room,hu] at hr
    exact ⟨by linarith,(first_true one_pos hu (hs hx)).le⟩
  linarith [threshold.1.2]

end
end Tidal.Guess
