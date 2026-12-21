import Tidal.Balance.Danger
import Mathlib.Topology.Algebra.Order.Floor

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (Point point_ae)

/-- Only the opposite tail enters the one-step decision. -/
def vote (light : Bool) (v : ℕ → Bool) (n : ℕ) (t : ℝ) :=
  decide (gaussMap^[n+1] t ∈ delay (choice light v n t))

def testRow (x : ℝ) (i : ℕ) (b : Bool) := (letter x i,vote b (letter x) i x)

def constantAt {α : Type} (F : ℝ → α) (x : ℝ) := ∀ᶠ y in 𝓝 x, F y = F x

variable {x z : ℝ} {n : ℕ}

theorem continuous_map (hx : Point x) : ContinuousAt gaussMap x := by
  have ht : 0 < Int.fract (1/x) := (hx.iter 1).1.1
  exact (continuousAt_fract (show 1/x ≠ ⌊1/x⌋ from (sub_pos.mp ht).ne')).comp
    (continuousAt_const.div continuousAt_id hx.1.1.ne')

theorem continuous_tail (hx : Point x) (i : ℕ) : ContinuousAt gaussMap^[i] x := by
  induction i with
  | zero => exact continuousAt_id
  | succ i ih => rw [Function.iterate_succ']; exact (continuous_map (hx.iter i)).comp ih

theorem comparison (hx : Point x) (hn : gaussMap^[n] x ≠ z) :
    ∀ᶠ y in 𝓝 x, (gaussMap^[n] y < z ↔ gaussMap^[n] x < z) ∧
      (gaussMap^[n] y ≤ z ↔ gaussMap^[n] x ≤ z) := by
  rcases hn.lt_or_gt with h|h
  · filter_upwards [(continuous_tail hx n).eventually (eventually_lt_nhds h)] with y hy
    exact ⟨iff_of_true hy h,iff_of_true hy.le h.le⟩
  filter_upwards [(continuous_tail hx n).eventually (eventually_gt_nhds h)] with y hy
  exact ⟨iff_of_false hy.not_gt h.not_gt,iff_of_false hy.not_ge h.not_ge⟩

theorem bit_stable (i : ℕ) : ∀ᵐ x ∂phase, ∀ᶠ y in 𝓝 x, letter y i = letter x i := by
  filter_upwards [point_ae,off i median] with x hx hn
  filter_upwards [comparison hx hn] with y hy
  simp only [letter,bit,hy.1]

theorem delay_stable (i : ℕ) (q : Bool → ℝ) :
    ∀ᵐ x ∂phase, ∀ᶠ y in 𝓝 x, (gaussMap^[i] y ∈ delay q ↔ gaussMap^[i] x ∈ delay q) := by
  filter_upwards [point_ae,bit_stable i,bit_stable (i+1),off i (q true),off i (q false)]
    with x hx hb hc hh hl
  filter_upwards [hb,hc,comparison hx hh,comparison hx hl] with y h₁ h₂ h₃ h₄
  simp only [letter,Function.iterate_succ_apply'] at h₁ h₂
  simp only [delay,part,pair,prepend,color,mem_union,mem_inter_iff,mem_ofPred_eq,
    mem_Iio,h₁,h₂,h₃.1,h₄.1]

theorem vote_stable (light : Bool) (v : ℕ → Bool) (i : ℕ) :
    ∀ᵐ x ∂phase, constantAt (vote light v i) x := by
  induction i generalizing v with
  | zero =>
    filter_upwards [delay_stable 1 (cut (bulk light) v 1)] with x hx
    filter_upwards [hx] with y hy
    simp only [vote,choice,Nat.zero_add,hy]
  | succ i ih =>
    by_cases h : v 0 = true
    · filter_upwards [delay_stable (i+2) (cut (bulk light) v (i+2))] with x hx
      filter_upwards [hx] with y hy
      simp only [vote,choice,h,if_true,hy]
    by_cases h' : v 1 = true
    · filter_upwards [point_ae,off 0 (1/2),
        delay_stable (i+2) (cut (row 1) (shift v) (i+1)),
        delay_stable (i+2) (cut (row 2) (shift v) (i+1))] with x hx hn h₁ h₂
      filter_upwards [comparison hx hn,h₁,h₂] with y hy hj hk
      simp only [Function.iterate_zero_apply] at hy
      cases le_or_gt x (1/2) with
      | inl ht => simp only [vote,choice,h,Bool.false_eq_true,if_false,h',if_true,hy.2,ht,hk]
      | inr ht => simp only [vote,choice,h,Bool.false_eq_true,if_false,h',if_true,hy.2,ht.not_ge,hj]
    have hu := volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
      (measurePreserving_gaussMap.quasiMeasurePreserving.ae
        (gaussMeasure_absolutelyContinuous.ae_le (ih (shift v))))
    filter_upwards [point_ae,hu] with x hx hv
    have hh : ∀ᶠ t in 𝓝 (gaussMap x), vote light (shift v) i t =
        vote light (shift v) i (gaussMap x) := hv
    filter_upwards [(continuous_map hx).eventually hh] with y hy
    simp only [vote,choice,h,Bool.false_eq_true,if_false,h',Function.iterate_succ_apply,
      decide_eq_decide] at hy ⊢
    exact decide_eq_decide.mp hy

theorem tests_stable : ∀ᵐ x ∂phase, ∀ n b, ∀ᶠ y in 𝓝 x, testRow y n b = testRow x n b := by
  have hv (n : ℕ) (b : Bool) : ∀ᵐ x ∂phase, ∀ v : ℕ → Bool, constantAt (vote b v n) x := by
    let ext (u : Fin (n+1) → Bool) (i : ℕ) := if h : i < n+1 then u ⟨i,h⟩ else false
    filter_upwards [ae_all_iff.mpr fun u => vote_stable b (ext u) n] with x hx v
    let u (i : Fin (n+1)) := v i
    have he : vote b v n = vote b (ext u) n := by
      ext t
      simp only [vote,choice_eq (v := v) (n := n) (u := ext u)
        (fun i hi => by simp only [ext,dif_pos hi,u]) b]
    rw [he]
    exact hx u
  filter_upwards [ae_all_iff.mpr bit_stable,ae_all_iff.mpr fun n => ae_all_iff.mpr (hv n)]
    with x hx hy n b
  have he := (eventually_all_finite (finite_Iio (n+1))).mpr (fun i _ => hx i)
  filter_upwards [he,hy n b (letter x)] with y hh ht
  have hi : vote b (letter y) n y = vote b (letter x) n y := by
    rw [vote,vote,choice_eq (n := n) (u := letter x) (fun i hu => hh i hu)]
  exact Prod.ext (hh n (Nat.lt_succ_self n)) (hi.trans ht)

/-- For each fixed lookahead, stability is uniform off a set of
arbitrarily small phase measure, simultaneously for both decisions. -/
def Stable (L : ℕ) (x y : ℝ) := ∀ i ≤ L, ∀ b, testRow y i b = testRow x i b

theorem robust (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : Set ℝ, phase.real R ≤ δ ∧ ∃ ρ > 0, ∀ x ∉ R, ∀ y, |x-y| ≤ ρ → Stable L x y := by
  let r (n : ℕ) : ℝ := 1/(n+1:ℝ)
  let U (n : ℕ) := {x | ∀ y : ℝ, |x-y| ≤ r n → Stable L x y}
  let S (n : ℕ) := (interior (U n))ᶜ
  have ha : Antitone S := by
    intro n m h
    apply compl_subset_compl.mpr
    apply interior_mono
    intro x hx y hy
    exact hx y (hy.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 1)))
  have he : phase (⋂ n, S n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp tests_stable)
    intro x h hx
    have hh : ∀ᶠ y in 𝓝 x, Stable L x y :=
      (eventually_all_finite (finite_Iic L)).mpr fun i _ => eventually_all.mpr (hx i)
    obtain ⟨d,hd,hm⟩ := Metric.eventually_nhds_iff.mp hh
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (half_pos hd))).exists
    apply mem_iInter.mp h n
    rw [mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨d/2,half_pos hd,?_⟩
    intro z hz y hy i hi b
    rw [Metric.mem_ball,Real.dist_eq] at hz
    have h₁ : dist z x < d := by rw [Real.dist_eq]; linarith
    have h₂ : dist y x < d := by
      rw [Real.dist_eq]
      change r n < d/2 at hn
      linarith [abs_sub_le y z x,abs_sub_comm z y]
    exact (hm h₂ i hi b).trans (hm h₁ i hi b).symm
  have ht := tendsto_measure_iInter_atTop (μ := phase)
    (fun n => (isOpen_interior (s := U n)).measurableSet.compl.nullMeasurableSet)
    ha ⟨0,measure_ne_top phase _⟩
  rw [he] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_le_const (ENNReal.ofReal_pos.mpr hδ)).exists
  refine ⟨S n,?_,r n,by unfold r; positivity,fun _ hx => interior_subset (not_not.mp hx)⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hδ.le)

end
end Tidal.Balance
