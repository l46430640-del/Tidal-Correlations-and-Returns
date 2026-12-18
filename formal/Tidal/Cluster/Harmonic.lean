import Tidal.Cluster.Block
import Tidal.Cluster.Prefixes

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {M H p : ℕ} {x b : ℝ} {E : Set ℝ}

private theorem harmonic (hH : (M+1)^2 ≤ H) :
    log H/2 ≤ ∑ i ∈ Finset.range (H+1-M), 1/(i+(M+1):ℝ) := by
  let f := fun i : ℕ => log (i+(M+1):ℝ)
  have h₁ (i : ℕ) : f (i+1)-f i ≤ 1/(i+(M+1):ℝ) := by
    simpa [f,add_right_comm _ (1:ℝ) (M+1)] using
      (Trim.log_step (by positivity : 0 < (i+(M+1):ℝ))).2
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => h₁ i)
  rw [Finset.sum_range_sub]
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hH
  have h₁ := log_le_log (by positivity : (0:ℝ) < (M+1)^2)
    (show (M+1:ℝ)^2 ≤ H by exact_mod_cast hH)
  have h₂ := log_le_log (show (0:ℝ) < H by exact_mod_cast hp)
    (show (H:ℝ) ≤ (↑(H+1-M):ℝ)+(M+1) by exact_mod_cast (by omega : H ≤ H+1-M+(M+1)))
  rw [log_pow,Nat.cast_ofNat] at h₁
  unfold f
  rw [Nat.cast_zero,zero_add]
  linarith only [h₁,h₂]

/-- Summing over a further large digit gives a harmonic gain. -/
theorem children (x : ℝ) (p : ℕ) (hM : 400000000 ≤ M) (hH : (M+1)^2 ≤ H)
    (hb : 0 ≤ b) (hE : MeasurableSet E)
    (hc : ∀ y, Point y → Agree p x y → M ≤ digit y p → digit y p ≤ H →
      ENNReal.ofReal (b/Q y (p+1)) ≤ volume (cyl y (p+1) \ E)) :
    ENNReal.ofReal (log H/2*(b/Q x p)) ≤ volume (cyl x p \ E) := by
  choose y hy ha hd using fun i : ℕ => Watch.extension x p ⟨i+M,by omega⟩
  have hv (i : ℕ) : digit (y i) p = i+M := hd i
  let J := Finset.range (H+1-M)
  let B := fun i => cyl (y i) (p+1) \ E
  have hm (i : ℕ) : MeasurableSet (B i) := (measurableSet_gaussCylinder _).diff hE
  have hs : (⋃ i ∈ J, B i) ⊆ cyl x p \ E :=
    iUnion₂_subset fun i _ => sdiff_subset_sdiff_left (contained (ha i))
  have hj : Set.PairwiseDisjoint (J : Set ℕ) B := by
    intro i _ j _ h
    have hw : word (y i) (p+1) ≠ word (y j) (p+1) := by
      intro he
      have h₀ := label (hy i) (hy j) (same_word.mpr he) p.lt_succ_self
      rw [hv,hv] at h₀
      omega
    exact (gaussWords_disjoint _ hw).mono sdiff_subset sdiff_subset
  have hq := Q_pos x p
  have hh (i) (hi : i ∈ J) :
      ENNReal.ofReal (1/(i+(M+1):ℝ)*(b/Q x p)) ≤ volume (B i) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (hc _ (hy i) (ha i) (by rw [hv]; omega) (by
        have := Finset.mem_range.mp hi
        rw [hv]; omega))
    have he := (advance (hy i) p).2
    rw [hv,← same_Q (ha i)] at he
    push_cast at he
    rw [one_div,inv_mul_eq_div,div_div,mul_comm (Q x p)]
    exact div_le_div_of_nonneg_left hb (Q_pos ..) (by linarith only [he])
  refine le_trans ?_ (measure_mono hs)
  rw [measure_biUnion_finset hj (fun i _ => hm i)]
  refine le_trans ?_ (Finset.sum_le_sum hh)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (harmonic hH) (by positivity))

/-- At zero the fixed digit 1 costs at most a factor two, both
in length of the reciprocal denominator and in the growth bound. -/
theorem step (x : ℝ) (p : ℕ) (z : Bool) (hM : 400000000 ≤ M) (hH : (M+1)^2 ≤ H)
    (hb : 0 ≤ b) (hE : MeasurableSet E)
    (hc : ∀ y, Point y → Agree p x y → allowed z (digit y p) → (z = true → M ≤ digit y p) →
      Q y (p+1) ≤ (H+1:ℝ)^(if z then 1 else 0 : ℕ)*2*Q x p →
      ENNReal.ofReal (b/Q y (p+1)) ≤ volume (cyl y (p+1) \ E)) :
    ENNReal.ofReal (log H^(if z then 1 else 0 : ℕ)/2*(b/Q x p)) ≤
      volume (cyl x p \ E) := by
  have hq := Q_pos x p
  cases z with
  | true =>
    simp only [if_true,pow_one] at hc ⊢
    apply children x p hM hH hb hE
    intro y hy ha hd ht
    apply hc _ hy ha (hM.trans hd) (fun _ => hd)
    refine (advance hy p).2.trans ?_
    rw [← same_Q ha]
    apply mul_le_mul_of_nonneg_right _ hq.le
    linarith only [show (digit y p:ℝ) ≤ H by exact_mod_cast ht,Nat.cast_nonneg (α := ℝ) H]
  | false =>
    obtain ⟨y,hy,ha,hd⟩ := Watch.extension x p ⟨1,by decide⟩
    have he := (advance hy p).2
    change digit y p = 1 at hd
    rw [hd,← same_Q ha,Nat.cast_one,one_add_one_eq_two] at he
    simp only [Bool.false_eq_true,if_false,pow_zero,one_mul] at hc ⊢
    refine le_trans ?_ (measure_mono (sdiff_subset_sdiff_left (contained ha)))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hc y hy ha hd (by simp) he)
    rw [one_div,inv_mul_eq_div,div_div,mul_comm (Q x p)]
    exact div_le_div_of_nonneg_left hb (Q_pos ..) he

end
end Tidal.Cluster
