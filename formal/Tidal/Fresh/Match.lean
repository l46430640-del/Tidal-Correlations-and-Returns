import Tidal.Fresh.Against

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
variable {u : ℕ → Bool} {n k : ℕ} {f g : ℕ → ℕ} {δ C : ℝ}

def unusual (u : ℕ → Bool) (n : ℕ) (δ C : ℝ) :=
  {y : ℝ | ∃ k f g, Fits n k f ∧ Fits n k g ∧
    δ*n+C*(n-(k:ℝ)) < |misses u (bits y) f g k - k/2|}

theorem cap (u : ℕ → Bool) {y : ℝ} (hg : Fits n k g) (f : ℕ → ℕ) :
    |misses u (bits y) f g k - k/2| ≤ n := by
  obtain ⟨ha,hb⟩ := misses_range u (bits y) f g k
  have ht : (k:ℝ) ≤ n := Nat.cast_le.mpr hg.size
  rw [abs_le]
  constructor <;> linarith

theorem uniform (hd : 0 < δ) :
    ∃ C > 0, ∃ a > 0, ∀ᶠ n : ℕ in atTop, ∀ u,
      phase (unusual u n δ C) ≤ ENNReal.ofReal (exp (-a*n)) := by
  obtain ⟨c,hc,h⟩ := one_bound hd
  let a := c/3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨η,hη,hcount⟩ := count ha
  refine ⟨1/η,by positivity,a,ha,?_⟩
  filter_upwards [h] with n hn u
  let R := keep η n ×ˢ keep η n
  let V (v : Finset ℕ × Finset ℕ) :=
    if v.1.card = v.2.card then bad u n v.1.card (indices n v.1) (indices n v.2) δ else ∅
  have bound (v) (hv : v ∈ R) : phase (V v) ≤ ENNReal.ofReal (exp (-c*n)) := by
    unfold V
    split
    next he =>
      refine hn _ _ _ _ ?_
      rw [he]
      exact fits_indices (kept.mp (Finset.mem_product.mp hv).2).1
    simp
  have cover : unusual u n δ (1/η) ⊆ ⋃ v ∈ R, V v := by
    rintro y ⟨k,f,g,hf,hg,ht⟩
    have hu := ht.trans_le (cap _ hg f)
    have hz : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr hf.size)
    have hv : (n:ℝ)-k ≤ η*n := by
      rw [one_div,← div_eq_inv_mul] at hu
      rw [mul_comm η,← div_le_iff₀ hη]
      linarith only [hu,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]
    obtain ⟨s,hs,hk,hf'⟩ := hf.realize
    obtain ⟨t,ht',hk',hg'⟩ := hg.realize
    refine mem_iUnion.mpr ⟨(s,t),mem_iUnion.mpr ⟨Finset.mem_product.mpr
      ⟨kept.mpr ⟨hs,by rw [hk]; exact hv⟩,kept.mpr ⟨ht',by rw [hk']; exact hv⟩⟩,?_⟩⟩
    simp only [V,hk,hk',if_true,bad,mem_ofPred_eq]
    have he : misses u (bits y) (indices n s) (indices n t) k = misses u (bits y) f g k := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hf' _ (Finset.mem_range.mp hi),hg' _ (Finset.mem_range.mp hi)]
    rw [he]
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hz)).trans ht.le
  refine (measure_mono cover).trans ((measure_biUnion_finset_le ..).trans
    ((Finset.sum_le_sum bound).trans ?_))
  unfold R
  rw [Finset.sum_const,Finset.card_product,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),Nat.cast_mul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ exp (a*n)*exp (a*n)*exp (-c*n) := by gcongr <;> exact hcount n
    _ = _ := by rw [← exp_add,← exp_add]; unfold a; congr 1; ring

/-- Tail tests of every length beyond b, with arbitrary fixed comparison bits. -/
def exclude (δ C : ℝ) (b : ℕ) (u : ℕ → Bool) :=
  ⋃ m, unusual u (m+b) δ C

theorem vanishing (hd : 0 < δ) :
    ∃ C > 0, ∀ d > 0, ∀ᶠ b in atTop, ∀ u, phase (exclude δ C b u) ≤ ENNReal.ofReal d := by
  obtain ⟨C,hC,a,ha,h⟩ := uniform hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨C,hC,fun d hd => ?_⟩
  let F := fun m : ℕ => exp (-a*m)
  have hs : Summable F := exp_summable ha
  filter_upwards [eventually_ge_atTop N,(tendsto_sum_nat_add F).eventually
    (eventually_lt_nhds hd)] with b hb h' u
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum
    (fun i => hN (i+b) (hb.trans (Nat.le_add_left ..)) u)).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (exp_pos _).le) ((summable_nat_add_iff b).mpr hs)]
  exact ENNReal.ofReal_le_ofReal h'.le

end
end Tidal.Fresh
