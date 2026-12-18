import Tidal.Fan.Target
import Tidal.Fan.Approach

open Set Filter Topology Real
namespace Tidal.Fan
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near Sign side)

variable {x y z σ : ℝ} {g n : ℕ}

theorem prior (hy : Base y) (hz : Base z) (ha : Agree n y z)
    (he : bits y n = bits z n) : ∀ i ≤ n, bits y i = bits z i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact he
  | of_succ j hj ih =>
    rw [Echo.rule hy j,Echo.rule hz j,Streak.matching hy.typical.1 hz.typical.1 ha hj,ih]

structure Delay (u v : ℕ → Bool) (r s : ℕ → ℕ) (g n : ℕ) : Prop where
  bit : First (fun i => u i ≠ v i) g
  digit : First (fun i => r i ≠ s i) n
  run : Streak.Run u v r s g n
  before : g ≤ n
  old : r n = 2
  new : s n = if u n then 1 else 3

theorem shorten (hx : Base x) (hy : Base y) (hz : Base z)
    (ha : Agree n x y) (hg : First (differs x y) g)
    (hgn : g ≤ n) (hb : bits x n ≠ bits y n) (ht : digit x n = 2)
    (he : |z-branch x n (next (gaussMap^[n] x))| < len x n/200) :
    Delay (bits x) (bits z) (digit x) (digit z) g n := by
  obtain ⟨h₁,h₂⟩ := branch_ball (next_mem _) hz.typical.1 he
  obtain ⟨h₃,h₄⟩ := flip h₂
  have hu : bits y n = bits z n :=
    (Bool.not_eq_iff.mpr hb).symm.trans (Bool.not_eq_iff.mpr h₃)
  have hh := prior hy hz (show Agree n y z from
    fun i hi => (ha i hi).symm.trans (h₁ i hi)) hu
  have ht' : digit z n = if bits x n then 1 else 3 := by
    simpa only [digit,bits,bit,decide_eq_true_eq] using h₄
  have hf : First (fun i => bits x i ≠ bits z i) g := by
    refine ⟨?_,fun i hi => ?_⟩
    · dsimp only
      rw [← hh g hgn]
      exact hg.1
    dsimp only
    rw [← hh i (hi.le.trans hgn)]
    exact hg.2 i hi
  refine ⟨hf,⟨?_,fun i hi => not_not.mpr (Streak.matching hx.typical.1 hz.typical.1 h₁ hi)⟩,
    Streak.run hx hz h₁ hf.1,hgn,ht,ht'⟩
  dsimp only
  rw [ht,ht']
  split <;> decide

variable {l R : ℝ} {H : Set ℝ} {f : ℝ → ℝ}

/-- Stop a given alternating run at a chosen common two. -/
theorem stop (hx : Base (f l)) (hy : Base y) (hz : ∀ ε ∈ H, Base (f (l+ε)))
    (hm : Reach f l σ R (len (f l) n) H) (hs : Sign σ) (hd : 0 < σ*(y-f l))
    (ha : Agree n (f l) y) (hg : First (differs (f l) y) g)
    (hgn : g ≤ n) (hb : bits (f l) n ≠ bits y n) (ht : digit (f l) n = 2) :
    ∃ ε ∈ H, ε ∈ Ioo 0 (R*len (f l) n) ∧
      Delay (bits (f l)) (bits (f (l+ε))) (digit (f l)) (digit (f (l+ε))) g n := by
  have hu := Streak.monotone hx.typical.1 hy.typical.1 ha hs hd
  have he := ahead (hs.side n) hu hb
  have hv : next (gaussMap^[n] (f l)) ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := next_mem (gaussMap^[n] (f l))
    exact ⟨by linarith,by linarith⟩
  obtain ⟨ε,hε,hr,h₁⟩ := hm _ (to_target hx.typical.1 hs hv he)
  exact ⟨ε,hε,hr,shorten hx hy (hz ε hε) ha hg hgn hb ht h₁⟩

end
end Tidal.Fan
