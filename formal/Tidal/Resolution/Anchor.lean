import Tidal.Resolution.Records
import Tidal.Alert.Decision

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory Crossover
open scoped Classical ENNReal
open Letter (bits)
open Alert (row split)

/-- The number of initial rows with both bit and length in common. -/
def shared (x y : ℝ) := sInf {n | row x n ≠ row y n}

variable {x y l ε : ℝ} {f : ℝ → ℝ} {E D : Set ℝ} {k : ℕ}

theorem first (hx : Point x) (hy : Point y) (hd : x ≠ y) :
    split id x y (shared x y) := by
  have h : {n | row x n ≠ row y n}.Nonempty :=
    ⟨_,fun he => (Echo.diverge hx hy hd).2 (congrArg Prod.snd he)⟩
  exact ⟨Nat.sInf_mem h,fun _ hi he => hi.not_ge (Nat.sInf_le he)⟩

theorem agree (hx : Point x) (hy : Point y) (ha : split id x y k) :
    Agree k x y ∧ Bits x y k ∧ (bits x k ≠ bits y k ∨ digit x k ≠ digit y k) := by
  have he (i : ℕ) (hi : i < k) : row x i = row y i := not_not.mp (ha.2 i hi)
  refine ⟨fun i hi => ?_,fun i hi => congrArg Prod.fst (he i hi),?_⟩
  · apply PNat.eq
    rw [hx.nat_digit,hy.nat_digit]
    exact congrArg Prod.snd (he i hi)
  by_contra! hn
  exact ha.1 (Prod.ext hn.1 hn.2)

theorem shared_top (h : Echo.Uniform E f) (hl : l ∈ E)
    (hd : D ⊆ Ioi 0) (ht : ∀ ε ∈ D, l+ε ∈ E) :
    Tendsto (fun ε => shared (f l) (f (l+ε))) (𝓝[D] 0) atTop := by
  obtain ⟨K,_,hg⟩ := h.regular.guard
  obtain ⟨L,_,hL⟩ := h.comparison
  have hx := mem_image_of_mem f hl
  refine tendsto_atTop.mpr fun n => ?_
  let r := exp (Watch.time (f l) 0-Watch.time (f l) n-K*log (size n))
  have hr : 0 < r/exp L := div_pos (exp_pos _) (exp_pos _)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with ε hε hε'
  have hy := ht _ hε
  have hp : 0 < ε := hd hε
  have hu := (hL _ hy _ hl).2
  rw [add_sub_cancel_left,abs_of_pos hp] at hu
  have hh := hg _ hx 0 n (Nat.zero_le _) (f (l+ε)) (hu.trans
    (by rw [mul_comm]; exact ((lt_div_iff₀ (exp_pos _)).mp hε').le))
  rw [Nat.sub_zero,Function.iterate_zero_apply] at hh
  have ha := first (h.regular.point _ hx) (h.regular.point _ (mem_image_of_mem f hy))
    (h.distinct hl hy (lt_add_of_pos_right _ hp).ne)
  exact le_of_not_gt fun hn =>
    ha.1 (Prod.ext (hh.2 _ hn.le).1.symm (hh.2 _ hn.le).2.symm)

def square (n : ℕ) : ℝ := 1/size n^2

theorem square_scale : Scale square := by
  intro n
  have hp := size_pos n
  exact ⟨by unfold square; positivity,one_div_le_one_div_of_le one_pos
    (one_le_pow₀ (one_lt_two.le.trans (size_le n))) |>.trans_eq one_div_one⟩

/-- At the first unequal row the whole pullback must fit in a polynomial
multiple of the step. No maximal depth or subsequent digit is used. -/
structure Shell (A x y ε : ℝ) (k : ℕ) : Prop where
  lower : ε ≤ A * len x k
  upper : len x k < ε * size k^4
  normalized : 1/size k^4 < Q x k ^ 2 * ε
  digits : Agree k x y
  bits : Bits x y k
  next : split id x y k

theorem shells (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f) :
    ∀ᵐ l ∂volume.restrict E, ∃ A ≥ (1:ℝ), ∀ᶠ k in atTop, ∀ ε > 0, l+ε ∈ E →
      shared (f l) (f (l+ε)) = k → Shell A (f l) (f (l+ε)) ε k := by
  obtain ⟨L,hp,hL⟩ := h.comparison
  filter_upwards [ae_restrict_mem he,separated h he hf square_scale
    (inverse_powers (by decide))] with l hl hs
  refine ⟨exp L,one_le_exp_iff.mpr hp,?_⟩
  filter_upwards [hs 1] with k hk ε hε he rfl
  have hx := h.regular.point _ (mem_image_of_mem f hl)
  have hy := h.regular.point _ (mem_image_of_mem f he)
  have ha := first hx hy (h.distinct hl he (lt_add_of_pos_right _ hε).ne)
  obtain ⟨hd,hb,ht⟩ := agree hx hy ha
  let n := shared (f l) (f (l+ε))
  have hn := hk ⟨_,he⟩ (fun i hi => congrArg Prod.snd (show row (f l) i = row (f (l+ε)) i
    from not_not.mp (ha.2 _ hi))) ht
  change 1*(1/size n^2)^2 < Q (f l) n ^ 2 * |l-(l+ε)| at hn
  rw [one_mul,one_div,inv_pow,← pow_mul,sub_add_cancel_left,abs_neg,abs_of_pos hε] at hn
  refine ⟨?_,?_,by rw [one_div]; exact hn,hd,hb,ha⟩
  · have hu := (hL _ hl _ he).1
    rw [sub_add_cancel_left,abs_neg,abs_of_pos hε] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (Watch.diameter hx hy hd) (exp_pos _).le)
  have hp := size_pos n
  have ht := Q_pos (f l) n
  apply lt_of_le_of_lt (len_bounds _ n).2
  rw [div_lt_iff₀ (by positivity)]
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at hn
  change 1 < ε * size n^4 * Q (f l) n ^ 2
  rw [mul_comm,← mul_assoc]
  exact hn

end
end Tidal.Resolution
