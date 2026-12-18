import Tidal.Fresh.Balance
import Tidal.Scan.Edits
import Tidal.Scan.Experiment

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

variable {q d : ℕ} {z : ℝ}

theorem Opening.full (ho : Opening u v p δ B C) (hq : q ≤ p) :
    misses u v id id q = q := by
  rw [misses,Finset.sum_congr rfl (f := fun i => if u (id i) ≠ v (id i) then (1:ℝ) else 0)
    (g := fun _ => (1:ℝ))
    (fun i hi => if_pos (ho.flip _ ((Finset.mem_range.mp hi).trans_le hq))),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]

theorem Opening.ordinary (ho : Opening u v p δ B C) (w : ℕ) :
    |misses u v id id w - (w+(min p w:ℕ):ℝ)/2| ≤ δ*w+B := by
  have ht := ho.tail.before ho.pos ho.nonneg ho.cost (Fits.identity w) (Fits.identity w)
  rw [debt,debt,ho.full (min_le_left ..),sub_self,mul_zero,add_zero] at ht
  convert ht using 2
  ring

theorem Opening.every (ho : Opening u v p δ B C) (hf : Fits w k f) (hh : Fits w k h) :
    |debt u v f h k| ≤ (min p w:ℕ)/2+δ*w+B+C*(w-(k:ℝ)) := by
  have ht := (abs_sub_abs_le_abs_sub _ _).trans (ho.tail.before ho.pos ho.nonneg ho.cost hf hh)
  have hu := range u v f h (min p k)
  have hk : ((min p k:ℕ):ℝ) ≤ min p w := Nat.cast_le.mpr (min_le_min_left _ hf.size)
  linarith only [hu,ht,hk]

/-- All of the first q discrepancies disappear if the first sample
on one side and the q-th sample on the other side are lost. -/
def skipOne (q i : ℕ) := if i < q then i else i+1

theorem fits_omit (q w : ℕ) : Fits w (w-1) (skipOne q) := by
  constructor
  · intro i j hij
    unfold skipOne
    split_ifs <;> omega
  intro i hi
  unfold skipOne
  split <;> omega

theorem Opening.slip (ho : Opening u v p δ B C) (hq : q+1 ≤ p) (hw : q+1 ≤ w) :
    misses u v (skipOne 0) (skipOne q) (w-1) + (q+1:ℕ) = misses u v id id w := by
  let r := w-(q+1)
  have h₁ : misses u v (skipOne 0) (skipOne q) q = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have h := Finset.mem_range.mp hi
    rw [skipOne,skipOne,if_neg (Nat.not_lt_zero _),if_pos h]
    exact if_neg (not_not.mpr (ho.next _ (by omega)))
  have h₂ := ho.full hq
  rw [show w-1 = q+r by omega]
  conv_rhs => rw [show w = (q+1)+r by omega]
  rw [misses,misses,Finset.sum_range_add,Finset.sum_range_add _ (q+1)]
  unfold misses at h₁ h₂
  rw [h₁,h₂,zero_add,add_comm]
  apply congrArg (_+·)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [skipOne,if_neg (show ¬ q+i < 0 by omega),if_neg (show ¬ q+i < q by omega),
    show q+i+1 = q+1+i by omega,id_eq]

theorem attained (hf : Fits w k f) (hh : Fits w k h) (hd : w-k ≤ d) (u v : ℕ → Bool) :
    misses u v f h k / k ∈ Scan.attainable u v w d := by
  obtain ⟨s,hs,hk,hf'⟩ := hf.realize
  obtain ⟨t,ht,hk',hh'⟩ := hh.realize
  refine ⟨s,hs,t,ht,hk.trans hk'.symm,hk.symm ▸ hd,?_⟩
  rw [Scan.errors,hk]
  apply congrArg (·/_)
  unfold misses
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hf' _ (Finset.mem_range.mp hi),hh' _ (Finset.mem_range.mp hi)]

theorem normalized (u v : ℕ → Bool) (hf : Fits w k f) (h : ℕ → ℕ) :
    0 ≤ misses u v f h k/k*w - misses u v f h k ∧
      misses u v f h k/k*w - misses u v f h k ≤ (w:ℝ)-k := by
  let R := misses u v f h k
  have hw := Nat.cast_le (α := ℝ) |>.mpr hf.size
  obtain ⟨ha,hb⟩ := misses_range u v f h k
  have hh : R/k*k = R := by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp [R,misses]
    exact div_mul_cancel₀ _ (by positivity)
  have he : R/k*w - R = R/k*((w:ℝ)-k) := by rw [mul_sub,hh]
  rw [show misses u v f h k = R from rfl,he]
  exact ⟨mul_nonneg (div_nonneg ha (by positivity)) (sub_nonneg.mpr hw),
    mul_le_of_le_one_left (sub_nonneg.mpr hw) (div_le_one_of_le₀ hb (by positivity))⟩

theorem Opening.bound (ho : Opening u v p δ B C) (hz : z ∈ Scan.attainable u v w d) :
    |z*w-w/2| ≤ (min p w:ℕ)/2+δ*w+B+(C+1/2)*d := by
  obtain ⟨s,hs,t,ht,he,hd,rfl⟩ := hz
  have hf := fits_indices hs
  have hh : Fits w s.card (indices w t) := by rw [he]; exact fits_indices ht
  have ht' := ho.every hf hh
  have hu := normalized u v hf (indices w t)
  have h₁ : (w:ℝ)-s.card ≤ d := by
    rw [← Nat.cast_sub hf.size]
    exact Nat.cast_le.mpr hd
  have h₂ := mul_le_mul_of_nonneg_left h₁ ho.cost
  unfold debt at ht'
  change |misses u v (indices w s) (indices w t) s.card / s.card*w-w/2| ≤ _
  rw [abs_le] at ht' ⊢
  constructor <;> linarith only [hu,h₁,h₂,ht']

theorem readout (u v : ℕ → Bool) (w : ℕ) :
    Scan.fraction u v w * w = misses u v id id w := by
  rcases Nat.eq_zero_or_pos w with rfl|hw
  · simp [misses]
  exact div_mul_cancel₀ _ (by positivity)

theorem Opening.move (ho : Opening u v p δ B C) (hq : q ≤ min p w) (hd : 1 ≤ d) :
    ∃ z ∈ Scan.attainable u v w d,
      |z*w - ((w+(min p w:ℕ):ℝ)/2-q)| ≤ δ*w+B+1 := by
  rcases Nat.eq_zero_or_pos q with rfl|hq'
  · refine ⟨Scan.fraction u v w,attained (Fits.identity w) (Fits.identity w) (by omega) _ _,?_⟩
    rw [readout,Nat.cast_zero,sub_zero]
    exact (ho.ordinary w).trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq'.ne'
  obtain ⟨hp,hw⟩ := le_min_iff.mp hq
  refine ⟨_,attained (fits_omit 0 w) (fits_omit q w) (by omega) _ _,?_⟩
  have he := ho.slip hp hw
  have hz := normalized u v (fits_omit 0 w) (skipOne q)
  rw [Nat.cast_sub (by omega : 1 ≤ w),Nat.cast_one] at hz ⊢
  have ht := ho.ordinary w
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [ht,hz,he]

theorem Opening.best (ho : Opening u v p δ B C) (hd : 1 ≤ d) (w : ℕ) :
    |Scan.best u v w d*w - ((w:ℝ)-(min p w:ℕ))/2| ≤ δ*w+B+(C+1)*d := by
  have he := Scan.best_attained u v w d
  obtain ⟨z,hz,ht⟩ := ho.move (le_refl (min p w)) hd
  have hl := ho.bound he.1
  have hw := mul_le_mul_of_nonneg_right (he.2 hz) (Nat.cast_nonneg (α := ℝ) w)
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hc := mul_nonneg ho.cost (Nat.cast_nonneg (α := ℝ) d)
  rw [abs_le] at hl ht ⊢
  constructor <;> linarith only [hw,ht,hl,hd',hc]

theorem Opening.fill (ho : Opening u v p δ B C) {x : ℝ}
    (hx : |x*w-w/2| ≤ (min p w:ℕ)/2) :
    ∃ z ∈ Scan.attainable u v w 1, |z*w-x*w| ≤ δ*w+B+2 := by
  let r : ℝ := (w+(min p w:ℕ):ℝ)/2-x*w
  rw [abs_le] at hx
  have h₁ : 0 ≤ r := by unfold r; linarith
  have h₂ : r ≤ min p w := by unfold r; linarith
  have h₃ : ⌊r⌋₊ ≤ min p w := Nat.floor_le_of_le h₂
  obtain ⟨z,hz,he⟩ := ho.move h₃ le_rfl
  refine ⟨z,hz,?_⟩
  rw [abs_le] at he ⊢
  have hv := Nat.floor_le h₁
  have hu := Nat.lt_floor_add_one r
  have hr : r = (w+(min p w:ℕ):ℝ)/2-x*w := rfl
  constructor <;> linarith only [he,hv,hu,hr]

end
end Tidal.Fresh
