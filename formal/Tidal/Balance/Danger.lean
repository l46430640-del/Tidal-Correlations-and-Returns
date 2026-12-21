import Tidal.Balance.Fixed
import Tidal.Balance.Merged

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (Point digit)
open Spelling (Neighbor past_range packet key witness_depth tally_next)
open Echo (splitAt)

def stream (x : ℝ) (n i : ℕ) := letter x (n+1+i)
def mode (D : ℝ) (u v : ℕ) := decide ((u:ℝ) < D ∧ v < 10000)
def quotaOnes (j : ℕ) (light : Bool) := if light then j+1 else j

def danger (j : ℕ) (light : Bool) (v : ℕ → Bool) :=
  {t | ∃ i, v i = true ∧ tally v (i+1) = quotaOnes j light ∧
    t ∈ risks light v (v (i+1)) (v (i+2)) i}

def exposed (j : ℕ) (D : ℕ → ℝ) (x y : ℝ) :=
  let n := splitAt x y
  gaussMap^[n+1] y ∈ danger j (mode (D n) (digit x n) (digit y n)) (stream x n)

def enough (E δ T : ℝ) := 3 ≤ T ∧ (E+δ)*10002 ≤ δ*T

variable {x y σ r δ : ℝ} {D : ℕ → ℝ} {n j i k : ℕ} {v : ℕ → Bool}
    {S A R : Set ℝ} {light b : Bool}

theorem count_mono (v : ℕ → Bool) : Monotone (tally v) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [tally_next]
  exact Nat.le_add_right ..

theorem last_unique (hi : v i = true) (hk : v k = true)
    (he : tally v (i+1) = tally v (k+1)) : i = k := by
  rcases lt_trichotomy i k with h|h|h
  · have hm := count_mono v (show i+1 ≤ k from h)
    rw [tally_next v k,hk,if_pos rfl] at he
    omega
  · exact h
  have hm := count_mono v (show k+1 ≤ i from h)
  rw [tally_next v i,hi,if_pos rfl] at he
  omega

theorem unique_risk (hs : S ⊆ danger j light v) (hn : S.Nonempty) :
    ∃ i, v i = true ∧ tally v (i+1) = quotaOnes j light ∧
      S ⊆ risks light v (v (i+1)) (v (i+2)) i := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi,he,_⟩ := hs hx
  refine ⟨i,hi,he,fun y hy => ?_⟩
  obtain ⟨k,hk,ht,ha⟩ := hs hy
  rwa [last_unique hi hk (he.trans ht.symm)]

theorem exposed_bundle (hs : S ⊆ danger j false v) (hn : S.Nonempty) :
    Bundle (Warning.error j) (v 0) S := by
  obtain ⟨i,hi,he,h⟩ := unique_risk hs hn
  exact (main_cover hi he _ _).mono h

theorem exposed_short (hs : S ⊆ danger j true v) (hn : S.Nonempty) :
    Short (j+1) (v 0) S := by
  obtain ⟨i,hi,he,h⟩ := unique_risk hs hn
  exact extra_cover hi he h

def combine (D : ℕ → ℝ) (x : ℝ) (A : Set ℝ) (n : ℕ) :=
  D n ≤ digit x n ∧ ∃ y ∈ A, splitAt x y = n ∧ digit y n < 10000

theorem phase_rate (hx : Point x) (hs : Streak.Sign σ) (hr : 0 < r)
    (hj : 0 < j) (hδ : 0 < δ)
    (ha : ∀ y ∈ A, σ*(y-x) ∈ Ioo 0 r ∧ Neighbor x y ∧
      enough (Warning.error j) δ (D (splitAt x y)) ∧ exposed j D x y) :
    volume A ≤ ENNReal.ofReal ((Warning.error j+δ)*r) := by
  have he := price_pos hj
  let M := combine D x A
  apply Spelling.groups M (by positivity) hx hs hr (fun _ hy => ⟨(ha _ hy).1,(ha _ hy).2.1⟩)
  intro i L hl hf
  let S := packet x A M i
  have h (y) (hy : y ∈ S) := (ha _ hy.1).2.1.info hx (witness_depth hy)
  have hp (y) (hy : y ∈ S) := (ha _ hy.1).2.1.point
  have hb (y) (hy : y ∈ S) : letter y (i.1+1) = stream x i.1 0 := (h y hy).2.2 _ (by omega)
  have hR (b : Bool) (hm : ∀ y ∈ S, mode (D i.1) (digit x i.1) (digit y i.1) = b) :
      (gaussMap^[i.1+1] '' S) ⊆ danger j b (stream x i.1) := by
    rintro _ ⟨y,hy,rfl⟩
    have ht := (ha _ hy.1).2.2.2
    dsimp only [exposed] at ht
    rwa [witness_depth hy,hm y hy] at ht
  change volume S ≤ _
  rcases S.eq_empty_or_nonempty with h₀|hn
  · simp [h₀]
  obtain ⟨v,hv⟩ := hn
  have hn' : (gaussMap^[i.1+1] '' S).Nonempty := ⟨_,v,hv,rfl⟩
  by_cases hm : M i.1
  · rw [eq_true hm] at hf
    have ht := (ha _ hv.1).2.2.1
    rw [witness_depth hv] at ht
    have hu := first_bit hx (ht.1.trans hm.1)
    refine merged hf hl hp (fun _ hy => (h _ hy).1)
      (fun _ hy => ((h _ hy).2.2 i.1 (by omega)).trans hu) hb (by linarith [ht.1])
      hm.1 ?_ he hδ ht.2 (exposed_bundle (hR false ?_) hn')
    · obtain ⟨y,hy,hy',hd⟩ := hm.2
      refine ⟨y,⟨hy,?_⟩,hd⟩
      rw [← hv.2]
      unfold key
      rw [hy',witness_depth hv,if_pos hm,if_pos hm]
    intro y _
    exact decide_eq_false fun h => hm.1.not_gt h.1
  rw [eq_false hm] at hf
  have hd (y) (hy : y ∈ S) : digit y i.1 = i.2 := by
    have hv' := congrArg Prod.snd hy.2
    simpa only [key,witness_depth hy,if_neg hm] using hv'
  refine le_trans (b := ENNReal.ofReal (Warning.error j*L)) ?_
    (ENNReal.ofReal_le_ofReal (by linarith only [mul_nonneg hδ.le hl]))
  rcases le_or_gt 10000 i.2 with ht|ht
  · refine tall_rate hf hl hp (fun _ hy => (h _ hy).1) hd ht hj hb
      (exposed_bundle (hR false ?_) hn')
    intro y hy
    exact decide_eq_false fun h => (ht.trans_eq (hd y hy).symm).not_gt h.2
  refine short_rate hf hl hp (fun _ hy => (h _ hy).1) hd hj hb
    (exposed_short (hR true ?_) hn')
  intro y hy
  have hu := (hd y hy).trans_lt ht
  exact decide_eq_true ⟨lt_of_not_ge (fun hv' => hm ⟨hv',y,hy.1,witness_depth hy,hu⟩),hu⟩

/-- Arbitrary phase exceptions in the visible tail have a uniformly
bounded cost. This includes all discontinuities of the cut rule. -/
theorem exceptional (hx : Point x) (hs : Streak.Sign σ) (hr : 0 < r)
    (ha : ∀ y ∈ A, σ*(y-x) ∈ Ioo 0 r ∧ Neighbor x y ∧ gaussMap^[splitAt x y+1] y ∈ R) :
    volume A ≤ ENNReal.ofReal (3*phase.real R*r) := by
  apply Spelling.groups (fun _ => False) (mul_nonneg (by norm_num) measureReal_nonneg)
    hx hs hr (fun _ hy => ⟨(ha _ hy).1,(ha _ hy).2.1⟩)
  intro i L hl hf
  let S := packet x A (fun _ => False) i
  have h (y) (hy : y ∈ S) := (ha _ hy.1).2.1.info hx (witness_depth hy)
  have hp (y) (hy : y ∈ S) := (ha _ hy.1).2.1.point
  have hd (y) (hy : y ∈ S) : digit y i.1 = i.2 := by
    have hv' := congrArg Prod.snd hy.2
    simpa only [key,witness_depth hy,if_false] using hv'
  refine Spelling.fixed_rate hf hl hp (fun _ hy => (h _ hy).1) hd
    (by norm_num : (0:ℝ) < 3) (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num))
    (fun y hy => ⟨y,hy,fun z hz => ?_⟩)
  · rintro _ ⟨y,hy,rfl⟩
    have ht := (ha _ hy.1).2.2
    rwa [witness_depth hy] at ht
  refine (hz.bounded (b := letter y (i.1+1)) rfl (past_range x i.1).1).trans ?_
  gcongr
  split <;> norm_num

end
end Tidal.Balance
