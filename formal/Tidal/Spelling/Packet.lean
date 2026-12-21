import Tidal.Spelling.Tube

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

open Echo (splitAt)
variable {x y z L σ : ℝ} {A : Set ℝ} {n k : ℕ} {i : ℕ × ℕ}

def cheap (x y : ℝ) (n : ℕ) := digit x n < 1000000000 ∧ digit y n < 1000000000

/-- Count matched ones between the first unequal length and a bit test.
A bounded pair of lengths at the split can pay for one further match. -/
def dueOnes (x y : ℝ) (g : ℕ) :=
  tally (fun i => letter x (splitAt x y+1+i)) (g-(splitAt x y+1)) -
    if cheap x y (splitAt x y) then 1 else 0

def between (x y : ℝ) := dueOnes x y (gap x y)

theorem same_next (hk : 0 < k) (h : k ≤ between x y) :
    y ∈ spell (letter x) (splitAt x y+2) := by
  unfold between dueOnes at h
  have hl := tally_le (fun i => letter x (splitAt x y+1+i)) (gap x y-(splitAt x y+1))
  intro i hi
  by_contra hd
  have he : gap x y ≤ i :=
    Nat.sInf_le (show i ∈ {j | differs x y j} from Ne.symm hd)
  omega

/-- Merge a whole depth exactly when the old digit is large
and the observed set reaches a small digit on the new side. -/
def merge (x : ℝ) (A : Set ℝ) (n : ℕ) :=
  1000000000 ≤ digit x n ∧ ∃ y ∈ A, splitAt x y = n ∧ digit y n < 10000

def key (x : ℝ) (M : ℕ → Prop) (y : ℝ) : ℕ × ℕ :=
  (splitAt x y,if M (splitAt x y) then 0 else digit y (splitAt x y))

def packet (x : ℝ) (A : Set ℝ) (M : ℕ → Prop) (i : ℕ × ℕ) :=
  {y ∈ A | key x M y = i}

structure Neighbor (x y : ℝ) : Prop where
  point : Point y
  distinct : x ≠ y
  bits : y ∈ spell (letter x) (splitAt x y+2)

theorem Neighbor.info (h : Neighbor x y) (hx : Point x) (hn : splitAt x y = n) :
    y ∈ cyl x n ∧ digit x n ≠ digit y n ∧ y ∈ spell (letter x) (n+2) := by
  subst n
  obtain ⟨ha,hd⟩ := Echo.diverge hx h.point h.distinct
  exact ⟨by rw [cyl,same_word.mp ha]; exact h.point.mem _,hd,h.bits⟩

structure Witness (x y : ℝ) (k : ℕ) : Prop where
  point : Point y
  distinct : x ≠ y
  excess : k ≤ between x y

theorem Witness.neighbor (h : Witness x y k) (hk : 0 < k) : Neighbor x y :=
  ⟨h.point,h.distinct,same_next hk h.excess⟩

theorem Witness.info (h : Witness x y k) (hx : Point x) (hk : 0 < k) (hn : splitAt x y = n) :
    y ∈ cyl x n ∧ digit x n ≠ digit y n ∧ y ∈ spell (letter x) (n+2) :=
  (h.neighbor hk).info hx hn

variable {M : ℕ → Prop}

theorem witness_depth (hy : y ∈ packet x A M i) : splitAt x y = i.1 :=
  congrArg Prod.fst hy.2

theorem separated (hx : Point x) (ha : ∀ y ∈ A, Neighbor x y)
    (hy : y ∈ packet x A M i) (hz : z ∈ A) (hj : i ≠ key x M z) (hu : z ∈ uIcc x y) :
    z ∈ cyl x i.1 ∧ digit y i.1 ≠ digit z i.1 ∧ letter y (i.1+1) = letter z (i.1+1) ∧
      (M i.1 → digit z i.1 = digit x i.1) := by
  have hn := witness_depth hy
  obtain ⟨hc,hd,hb⟩ := (ha _ hy.1).info hx hn
  obtain ⟨hc',hd',hb'⟩ := (ha _ hz).info hx rfl
  have hp := (ha _ hz).point
  have hv : IsPreconnected (cyl x i.1) :=
    isPreconnected_Ioo.image (Crossover.branch _ _)
      ((continuous_branch _ _ le_rfl).mono Ioo_subset_Icc_self)
  have hv' := hv.ordConnected.uIcc_subset (hx.mem _) hc hu
  have hi : i.1 ≤ splitAt x z := by
    by_contra! hh
    exact hd' (Streak.matching hx hp (same_word.mpr (hp.eq_word hv').symm) hh)
  refine ⟨hv',?_,(hb _ (by omega)).trans (hb' _ (by omega)).symm,?_⟩
  · intro he
    rcases hi.eq_or_lt with hl|hl
    · apply hj
      rw [← hy.2]
      unfold key
      rw [hn,← hl,he]
    exact hd ((Streak.matching hx hp (same_word.mpr (hp.eq_word hc').symm) hl).trans he.symm)
  intro hm
  rcases hi.eq_or_lt with hl|hl
  · exfalso
    apply hj
    rw [← hy.2]
    unfold key
    rw [hn,← hl,if_pos hm,if_pos hm]
  exact (Streak.matching hx hp (same_word.mpr (hp.eq_word hc').symm) hl).symm

def Matched (e : ℕ) (r : ℝ) :=
  ∀ (u : ℕ → Bool) (k : ℕ), 0 < k → ∀ S : Set ℝ,
    (∀ t ∈ S, Point t ∧ t ∈ target u k ∧ t ∈ spell u (stop u k+e)) → Portion r u k S

theorem certified : Matched 0 1 := by
  intro u k hk S hs
  exact ordinary hk (fun _ h => (hs _ h).2.1) (fun _ h => (hs _ h).1.1)

variable {e : ℕ} {r : ℝ}

theorem counted (x y : ℝ) {a b : ℕ} (hab : a ≤ b) :
    dueOnes x y a ≤ dueOnes x y b := by
  have hm (u) : Monotone (tally u) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [tally_next]
    exact Nat.le_add_right ..
  exact Nat.sub_le_sub_right (hm _ (Nat.sub_le_sub_right hab _)) _

private theorem through {j : ℕ} (hj : 0 < j)
    (hh : j ≤ tally (fun i => letter x (n+i)) (gap x y-e-n)) :
    let u (i) := letter x (n+i)
    gaussMap^[n] y ∈ target u j ∧ gaussMap^[n] y ∈ spell u (stop u j+e) := by
  let u (i) := letter x (n+i)
  obtain ⟨hl,ht,_⟩ := stopped hh
  change stop u j ≤ _ at hl
  change tally u (stop u j) = j at ht
  have hp := tally_le u (stop u j)
  have hs : gaussMap^[n] y ∈ spell u (stop u j+e) := by
    intro i hi
    rw [← Subsequence.letter_tail]
    by_contra hd
    have he : gap x y ≤ n+i := Nat.sInf_le (show n+i ∈ {j | differs x y j} from Ne.symm hd)
    omega
  change _ ∈ target u j ∧ _
  rw [target,if_pos ht]
  exact ⟨fun i hi => hs i (by omega),hs⟩

theorem packet_bound (hmass : Matched e r) (hr : 0 ≤ r) (hx : Point x) (hk : 0 < k) (hl : 0 ≤ L)
    (ha : ∀ y ∈ A, Witness x y k) (he : ∀ y ∈ A, k ≤ dueOnes x y (gap x y-e))
    (hf : Financed σ x i.1 (packet x A (merge x A) i) L (merge x A i.1)) :
    volume (packet x A (merge x A) i) ≤ ENNReal.ofReal (1.199*(r*peak k)*L) := by
  let u (j) := letter x (i.1+1+j)
  have h (y) (hy : y ∈ packet x A (merge x A) i) := (ha _ hy.1).info hx hk (witness_depth hy)
  have hp (y) (hy : y ∈ packet x A (merge x A) i) := (ha _ hy.1).point
  have ht (y) (hy : y ∈ packet x A (merge x A) i) :
      k ≤ tally u (gap x y-e-(i.1+1)) - if cheap x y i.1 then 1 else 0 := by
    have hm := he _ hy.1
    unfold dueOnes at hm
    rw [witness_depth hy] at hm
    exact hm
  have hs : Portion r u k (gaussMap^[i.1+1] '' packet x A (merge x A) i) := by
    apply hmass _ _ hk
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨(hp _ hy).iter _,through hk ((ht y hy).trans (Nat.sub_le ..))⟩
  rcases (packet x A (merge x A) i).eq_empty_or_nonempty with he|⟨v,hv⟩
  · simp [he]
  by_cases hm : merge x A i.1
  · rw [eq_true hm] at hf
    have h₁ : (3:ℝ) ≤ digit x i.1 :=
      by exact_mod_cast (show 3 ≤ digit x i.1 from le_trans (by decide) hm.1)
    have h₂ : letter x i.1 = true := by
      have hh := hx.reciprocal i.1
      have hp := (hx.iter i.1).1.1
      have ht' : 3 ≤ 1/gaussMap^[i.1] x := by linarith only [h₁,hh,(hx.iter (i.1+1)).1.1]
      exact decide_eq_true (show gaussMap^[i.1] x < median by
        linarith [(le_div_iff₀ hp).mp ht',threshold.1.1])
    refine pooled hr hf hk hl hp (fun y hy => (h y hy).1)
      (fun y hy => ((h y hy).2.2 i.1 (by omega)).trans h₂) hm.1 ?_ hs
    obtain ⟨y,hy,hn,hd⟩ := hm.2
    refine ⟨y,⟨hy,?_⟩,hd⟩
    rw [← hv.2]
    unfold key
    rw [hn,witness_depth hv,if_pos hm,if_pos hm]
  rw [eq_false hm] at hf
  have hd (y) (hy : y ∈ packet x A (merge x A) i) : digit y i.1 = i.2 := by
    have he := congrArg Prod.snd hy.2
    simpa only [key,witness_depth hy,if_neg hm] using he
  refine fixed hr hf hk hl hp (fun y hy => (h y hy).1) hd hs ?_
  rcases le_or_gt 10000 i.2 with ht'|ht'
  · exact .inl ht'
  right
  apply hmass _ _ (Nat.succ_pos k)
  rintro _ ⟨y,hy,rfl⟩
  have hh : cheap x y i.1 := by
    have hh : digit y i.1 < 10000 := (hd _ hy).trans_lt ht'
    exact ⟨lt_of_not_ge (fun h => hm ⟨h,y,hy.1,witness_depth hy,hh⟩),by omega⟩
  have hv := ht _ hy
  rw [if_pos hh] at hv
  refine ⟨(hp _ hy).iter _,through (e := e) (x := x) (y := y) (n := i.1+1)
    (Nat.succ_pos k) ?_⟩
  change k+1 ≤ tally u _
  omega

end
end Tidal.Spelling
