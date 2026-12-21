import Tidal.Balance.Envelope
import Tidal.Spelling.Metric

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (Point digit cyl)
open Spelling (recip)
open Spelling (Prior Financed past past_range toward room room_range threshold peak_pos)

variable {P L σ x y z : ℝ} {n j d : ℕ} {b : Bool} {S : Set ℝ}

private theorem ratio {a c q : ℝ} (hp : 0 < a)
    (ha : 1 ≤ (2.415-q)*a) (hc : 1 ≤ q*|a-c|) :
    a*c ≤ 2.415*|a-c| * a^2 := by
  have ht := mul_le_mul_of_nonneg_right ha (abs_nonneg (a-c))
  have hu := mul_le_mul_of_nonneg_right hc hp.le
  have hv : c ≤ 2.415*|a-c| * a := by linarith only [ht,hu,neg_le_abs (a-c)]
  linarith only [mul_le_mul_of_nonneg_left hv hp.le]

/-- The two contributions to distortion at a first one depend on
the same phase t and add to at most 2/(1-t²). -/
theorem low_cost (h : Prior σ n y z) (hb : letter y (n+1) = b) (hp : 0 ≤ P)
    (ht : gaussMap^[n+1] y ≤ 1/2) :
    (recip y n+P)*(recip z n+P) ≤ 2.415*|recip y n-recip z n| * (recip y n+P)^2 := by
  obtain ⟨hd,he⟩ := h.distance hb
  have hh : (1:ℝ) ≤ digit y n := by
    exact_mod_cast (show 1 ≤ digit y n by rw [← h.point.nat_digit]; exact (Entropy.digits y n).pos)
  let t := gaussMap^[n+1] y
  have hv : 0 < t := (h.point.iter _).1.1
  have hu : 1+t ≤ recip y n+P := by
    rw [recip,h.point.reciprocal]
    unfold t
    linarith
  have hx : 0 < recip y n+P := by linarith
  cases hi : toward σ n
  · have hd' : 0.41421 ≤ |recip y n-recip z n| := by
      rw [hi,room,if_neg Bool.false_ne_true] at hd
      cases b
      · have hv := le_of_not_gt (of_decide_eq_false hb)
        change median ≤ gaussMap^[n+1] y at hv
        rw [if_neg Bool.false_ne_true] at hd
        linarith [threshold.1.1]
      rw [if_pos rfl] at hd
      change 0 < gaussMap^[n+1] y at hv
      linarith [threshold.1.2]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left (he hi) P) hx.le).trans
      (by rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  rw [hi,room,if_pos rfl] at hd
  rw [← add_sub_add_right_eq_sub (recip y n) (recip z n) P]
  cases b
  · rw [if_neg Bool.false_ne_true] at hd
    apply ratio (q := 1.2) hx (by linarith)
    rw [add_sub_add_right_eq_sub]
    linarith [threshold.1.1]
  rw [if_pos rfl] at hd
  have hh' : t < median := of_decide_eq_true hb
  have hg : 0 < 1-t := by linarith [threshold.1.2]
  apply ratio (q := 1/(1-t)) hx
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ?_))
    · field_simp
      nlinarith [threshold.1.2]
    rw [div_le_iff₀ hg]
    linarith [threshold.1.2]
  rw [add_sub_add_right_eq_sub,div_mul_eq_mul_div,le_div_iff₀ hg]
  exact by simpa [t] using hd

theorem short_rate (hf : Financed σ x n S L False) (hl : 0 ≤ L)
    (ha : ∀ y ∈ S, Point y) (hc : ∀ y ∈ S, y ∈ cyl x n) (hd : ∀ y ∈ S, digit y n = d)
    (hj : 0 < j) (hb : ∀ y ∈ S, letter y (n+1) = b)
    (hs : Short (j+1) b (gaussMap^[n+1] '' S)) :
    volume S ≤ ENNReal.ofReal (Warning.error j*L) := by
  rcases S.eq_empty_or_nonempty with h|⟨u,hu⟩
  · simp [h]
  have he := (price_range hj).1
  have ht := peak_step j
  have hp := (past_range x n).1
  by_cases h : ∃ v ∈ S, gaussMap^[n+1] v ≤ 1/2
  · obtain ⟨v,hv,hh⟩ := h
    refine Spelling.fixed_rate hf hl ha hc hd (by norm_num : (0:ℝ) < 2.415)
      (by linarith only [hs.price,he,ht,peak_pos j]) ?_
    intro y hy
    rcases le_or_gt (gaussMap^[n+1] y) (1/2) with hm|hm
    · exact ⟨y,hy,fun _ hz => low_cost hz (hb _ hy) hp hm⟩
    refine ⟨v,hv,fun z hz => (low_cost hz (hb _ hv) hp hh).trans ?_⟩
    have hv' : 0 < recip v n := one_div_pos.mpr ((ha _ hv).iter _).1.1
    have hu' : recip v n ≤ recip y n := by
      rw [recip,recip,(ha _ hv).reciprocal,(ha _ hy).reciprocal,hd _ hv,hd _ hy]
      linarith
    gcongr
  push Not at h
  have hb' : b = false := by
    rw [← hb u hu]
    exact decide_eq_false (show ¬ gaussMap^[n+1] u < median by linarith [threshold.1.2,h _ hu])
  have hg := hs.upper hb' (by rintro _ ⟨y,hy,rfl⟩; exact h _ hy)
  refine Spelling.fixed_rate hf hl ha hc hd (by norm_num : (0:ℝ) < 3)
    (by linarith only [hg,he,ht,peak_pos j]) (fun y hy => ⟨y,hy,fun z hz => ?_⟩)
  simpa only [hb',Bool.false_eq_true,if_false] using hz.bounded (hb _ hy) hp

theorem tall_rate (hf : Financed σ x n S L False) (hl : 0 ≤ L)
    (ha : ∀ y ∈ S, Point y) (hc : ∀ y ∈ S, y ∈ cyl x n) (hd : ∀ y ∈ S, digit y n = d)
    (ht : 10000 ≤ d) (hj : 0 < j) (hb : ∀ y ∈ S, letter y (n+1) = b)
    (hs : Bundle (Warning.error j) b (gaussMap^[n+1] '' S)) :
    volume S ≤ ENNReal.ofReal (Warning.error j*L) := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  have hi : gaussMap^[n+1] '' S ⊆ J := image_subset_iff.mpr fun _ hy => ((ha _ hy).iter _).1
  obtain ⟨_,⟨v,hv,rfl⟩,hu⟩ := hs.allow (price_pos hj) hi (h.image _)
    (by rintro _ ⟨y,hy,rfl⟩; exact hb _ hy) (toward σ n)
  have hr : 0 < room (toward σ n) b (gaussMap^[n+1] v) := lt_of_lt_of_le (by norm_num)
    (room_range _ ((ha _ hv).iter _).1 (hb _ hv)).1
  refine Spelling.fixed_rate hf hl ha hc hd (show 0 < 1001/1000/room (toward σ n) b
    (gaussMap^[n+1] v) by positivity) ?_ (fun y hy => ⟨v,hv,fun z hz =>
      hz.tall (hb _ hv) (past_range x n).1 (ha _ hy) ((hd _ hv).trans (hd _ hy).symm)
        (by rwa [hd _ hy])⟩)
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  linarith only [hu]

end
end Tidal.Balance
