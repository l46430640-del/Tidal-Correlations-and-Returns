import Tidal.Fresh.Tail
import Tidal.Streak.Twos

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

open Subsequence (Fits fits_indices)
open Letter
variable {u v : ℕ → Bool} {n k p g w b : ℕ} {f h : ℕ → ℕ} {B δ C : ℝ}

def debt (u v : ℕ → Bool) (f h : ℕ → ℕ) (k : ℕ) :=
  misses u v f h k - k / 2

def Balance (u v : ℕ → Bool) (δ B C : ℝ) :=
  ∀ n k f h, Fits n k f → Fits n k h →
    |debt u v f h k| ≤ δ*n+B+C*(n-(k:ℝ))

theorem identity (u : ℕ → Bool) : endOf u 0 = u := by
  funext i
  simp [endOf]

theorem plus (u : ℕ → Bool) (p q : ℕ) : endOf (endOf u p) q = endOf u (p+q) := by
  funext i
  simp only [endOf,Nat.add_assoc]

theorem range (u v : ℕ → Bool) (f h : ℕ → ℕ) (k : ℕ) : |debt u v f h k| ≤ k/2 := by
  obtain ⟨ha,hb⟩ := misses_range u v f h k
  rw [debt,abs_le]
  constructor <;> linarith

def drop (p : ℕ) (f : ℕ → ℕ) := fun j => f (p+j) - p

theorem cut (hf : StrictMono f) (hh : StrictMono h) (p r : ℕ) :
    debt u v f h (p+r) = debt u v f h p +
      debt (endOf u p) (endOf v p) (drop p f) (drop p h) r := by
  have he : misses u v f h (p+r) = misses u v f h p +
      misses (endOf u p) (endOf v p) (drop p f) (drop p h) r := by
    rw [misses,Finset.sum_range_add]
    apply congrArg (_+·)
    refine Finset.sum_congr rfl fun i hi => ?_
    have h₁ := (Nat.le_add_right p i).trans (hf.id_le _)
    have h₂ := (Nat.le_add_right p i).trans (hh.id_le _)
    simp only [endOf,drop,Nat.add_sub_of_le h₁,Nat.add_sub_of_le h₂]
  rw [debt,he,debt,debt,Nat.cast_add]
  ring

theorem Balance.before (ha : Balance (endOf u p) (endOf v p) δ B C)
    (hd : 0 ≤ δ) (hb : 0 ≤ B) (hc : 0 ≤ C) (hf : Fits n k f) (hh : Fits n k h) :
    |debt u v f h k - debt u v f h (min p k)| ≤ δ*n+B+C*(n-(k:ℝ)) := by
  rcases le_total k p with hp|hp
  · rw [min_eq_right hp,sub_self,abs_zero]
    exact add_nonneg (by positivity)
      (mul_nonneg hc (sub_nonneg.mpr (Nat.cast_le.mpr hf.size)))
  have hn := hp.trans hf.size
  rw [min_eq_left hp]
  have he := cut (u := u) (v := v) hf.1 hh.1 p (k-p)
  rw [Nat.add_sub_of_le hp] at he
  have ht : Fits (n-p) (k-p) (drop p f) :=
    Fits.dropped (n := p) (k := n-p) (by rwa [Nat.add_sub_of_le hn])
  have ht' : Fits (n-p) (k-p) (drop p h) :=
    Fits.dropped (n := p) (k := n-p) (by rwa [Nat.add_sub_of_le hn])
  rw [he,add_sub_cancel_left]
  refine (ha _ _ _ _ ht ht').trans ?_
  rw [Nat.cast_sub hn,Nat.cast_sub hp]
  linarith only [mul_nonneg hd (Nat.cast_nonneg (α := ℝ) p)]

theorem Balance.prepend (ha : Balance (endOf u p) (endOf v p) δ B C)
    (hd : 0 ≤ δ) (hb : 0 ≤ B) (hc : 0 ≤ C) :
    Balance u v δ (B+p/2) C := by
  intro n k f h hf hh
  have ht := (abs_sub_abs_le_abs_sub _ _).trans (ha.before hd hb hc hf hh)
  have hs := (range u v f h (min p k)).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (min_le_left p k)) (by norm_num))
  linarith only [ht,hs]

theorem after_join (p : ℕ) (f : ℕ → ℕ) : drop p (Subsequence.join p p id f) = f := by
  funext i
  simp [drop,Subsequence.join]

theorem Balance.skip (ha : Balance u v δ B C) (p : ℕ) :
    Balance (endOf u p) (endOf v p) δ (B+(δ+1/2)*p) C := by
  intro n k f h hf hh
  have hf' := (Fits.identity p).joined hf
  have hh' := (Fits.identity p).joined hh
  have ht := ha _ _ _ _ hf' hh'
  rw [cut hf'.1 hh'.1 p k,after_join,after_join,Nat.cast_add,Nat.cast_add] at ht
  have hb := range u v (Subsequence.join p p id f) (Subsequence.join p p id h) p
  rw [abs_le] at ht hb ⊢
  constructor <;> linarith only [ht,hb]

theorem Balance.lag (ha : Balance u v δ B C) (hd : δ ≤ 1/4) (hp : ∀ i < p, u i = v i) :
    (p:ℝ) ≤ 4*B := by
  have ht := ha _ _ _ _ (Fits.identity p) (Fits.identity p)
  have hz : misses u v id id p = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (not_not.mpr (hp i (Finset.mem_range.mp hi)))
  rw [debt,hz,abs_le] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg p)]

theorem Balance.mono (ha : Balance u v δ B C) {A : ℝ} (he : B ≤ A) :
    Balance u v δ A C :=
  fun _ _ _ _ hf hh => (ha _ _ _ _ hf hh).trans (by gcongr)

theorem Balance.after (ha : Balance u v δ B C) (hd : δ ≤ 1/4) (hp : ∀ i < p, u i = v i) :
    Balance (endOf u p) (endOf v p) δ (4*B) C := by
  apply (ha.skip p).mono
  linarith only [ha.lag hd hp,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg p)]

/-- An initial stretch of alternating, opposite bits, followed by
an unbiased tail up to a uniform additive error. -/
structure Opening (u v : ℕ → Bool) (p : ℕ) (δ B C : ℝ) : Prop where
  pos : 0 ≤ δ
  nonneg : 0 ≤ B
  cost : 0 ≤ C
  flip : ∀ i < p, u i ≠ v i
  next : ∀ i, i+1 < p → u (i+1) = v i
  tail : Balance (endOf u p) (endOf v p) δ B C

theorem opening {s t : ℕ → ℕ} (ha : Balance (endOf u n) (endOf v n) δ B C)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/4) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hf : First (fun i => u i ≠ v i) g) (hr : Streak.Run u v s t g n) :
    (g:ℝ)-n ≤ 4*B ∧ Opening (endOf u g) (endOf v g) (n-g) δ (4*B) C := by
  have hp (i) (hi : i < g-n) : endOf u n i = endOf v n i :=
    not_not.mp (hf.2 (n+i) (by omega))
  constructor
  · have ht := ha.lag hd hp
    have hv : (g:ℝ) ≤ n+((g-n:ℕ):ℝ) := by exact_mod_cast (show g ≤ n+(g-n) by omega)
    linarith
  refine ⟨hδ,by positivity,hc,fun i hi => hr.1 _ ⟨Nat.le_add_right ..,by omega⟩,?_,?_⟩
  · intro i hi
    have h₁ := hr.1 (g+i) ⟨by omega,by omega⟩
    have h₂ := (hr.2 (g+i) ⟨by omega,by omega⟩).2.2.1
    rw [endOf,endOf,show g+(i+1) = g+i+1 by omega,h₂]
    exact Bool.not_eq_iff.mpr h₁
  have ht := ha.after hd hp
  rw [plus,plus,show n+(g-n) = g+(n-g) by omega] at ht
  rw [plus,plus]
  exact ht

end
end Tidal.Fresh
