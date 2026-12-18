import Tidal.Subsequence.Score
import Tidal.Subsequence.Path

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing Fluctuation
open Deviation (Pair bit mbit invariant)
open scoped ENNReal Classical

variable {n m : ℕ} {f : ℕ → ℕ}

theorem Fits.shave (hf : Fits (n+1) m f) (h0 : ∀ i < m, 0 < f i) :
    ∃ a, Fits n m a ∧ ∀ i < m, 1+a i = f i := by
  by_cases hm : m = 0
  · exact ⟨_,hm.symm ▸ Fits.empty n,by simp [hm]⟩
  refine ⟨fun i => f i-1,⟨fun i j hij => ?_,fun i hi => ?_⟩,fun i hi =>
    Nat.add_sub_of_le (h0 i hi)⟩
  · have ht := (h0 0 (by omega)).trans_le (hf.1.monotone (Nat.zero_le i))
    have := hf.1 hij
    dsimp
    omega
  have := h0 i hi
  have := hf.2 i hi
  dsimp
  omega

theorem dominate (n k : ℕ) {m : ℕ} {x y : ℝ} {f g : ℕ → ℕ}
    (hf : Fits n m f) (hg : Fits k m g)
    (he : ∀ i < m, letter x (f i) = letter y (g i)) :
    (54:ℝ)^m ≤ score n k (x,y)*54^(n+k) := by
  induction n generalizing k x y m f g with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hf.size
    simp [this,score,one_div]
  | succ n ih =>
    induction k generalizing x y m f g with
    | zero =>
      have : m = 0 := Nat.eq_zero_of_le_zero hg.size
      simp [this,score,one_div]
    | succ k ik =>
      rw [score]
      by_cases hb : bit x = bit y
      · have hf' := Fits.dropped (n := 1) (k := n) (show Fits (1+n) m f by rwa [add_comm])
        have hg' := Fits.dropped (n := 1) (k := k) (show Fits (1+k) m g by rwa [add_comm])
        have hh : ∀ i < m-1, letter (gaussMap x) (f (1+i)-1) =
            letter (gaussMap y) (g (1+i)-1) := by
          intro i hi
          have hl : 1 ≤ f (1+i) := (Nat.le_add_right ..).trans (hf.1.id_le _)
          have hr : 1 ≤ g (1+i) := (Nat.le_add_right ..).trans (hg.1.id_le _)
          rw [← Function.iterate_one gaussMap,← letter_tail,← letter_tail,
            Nat.add_sub_of_le hl,Nat.add_sub_of_le hr]
          exact he _ (by omega)
        refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 54)
          (show m ≤ m-1+1 by omega)).trans ?_
        rw [pow_succ]
        apply (mul_le_mul_of_nonneg_right (ih k hf' hg' hh) (by norm_num : (0:ℝ) ≤ 54)).trans
        simp only [takeTwo,dropRight,Function.comp_apply,Prod.swap_prod_mk,dropLeft,hb,if_true,
          add_zero,pow_add,pow_one]
        apply le_of_eq
        ring
      have hd : (∀ i < m, 0 < f i) ∨ (∀ i < m, 0 < g i) := by
        by_cases hz : m = 0
        · simp [hz]
        have h := he 0 (by omega)
        by_cases hl : f 0 = 0
        · have hr : 0 < g 0 := by
            by_contra! hu
            rw [hl,Nat.eq_zero_of_le_zero hu] at h
            exact hb h
          exact .inr fun i _ => hr.trans_le (hg.1.monotone (Nat.zero_le i))
        exact .inl fun i _ => (Nat.pos_of_ne_zero hl).trans_le (hf.1.monotone (Nat.zero_le i))
      have hb' := Ne.symm hb
      simp only [takeTwo,dropRight,Function.comp_apply,Prod.swap_prod_mk,dropLeft,hb,hb',if_false,
        zero_add,pow_add,pow_one]
      rcases hd with hl|hr
      · obtain ⟨a,ha,heq⟩ := hf.shave hl
        have hh : ∀ i < m, letter (gaussMap x) (a i) = letter y (g i) := by
          intro i hi
          rw [← Function.iterate_one gaussMap,← letter_tail,heq i hi]
          exact he _ hi
        refine (ih (k+1) ha hg hh).trans ?_
        rw [pow_add,pow_succ]
        have h0 := ((valid (n+1) k).unit (x,gaussMap y)).1
        linarith only [mul_nonneg h0 (show 0 ≤ (54:ℝ)^n * 54^k by positivity)]
      obtain ⟨a,ha,heq⟩ := hg.shave hr
      have hh : ∀ i < m, letter x (f i) = letter (gaussMap y) (a i) := by
        intro i hi
        rw [← Function.iterate_one gaussMap,← letter_tail,heq i hi]
        exact he _ hi
      refine (ik hf ha hh).trans ?_
      rw [pow_add,pow_succ]
      have h0 := ((valid n (k+1)).unit (gaussMap x,y)).1
      linarith only [mul_nonneg h0 (show 0 ≤ (54:ℝ)^n * 54^k by positivity)]

end
end Tidal.Subsequence
