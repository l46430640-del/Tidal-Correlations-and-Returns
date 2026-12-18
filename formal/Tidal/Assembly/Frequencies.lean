import Tidal.Assembly.Steps
import Tidal.Assembly.ComparisonBounds

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Spelling (peak peak_pos stationary density)
variable {δ d C σ α c : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
  {v : ℕ → ℕ → ℝ} {R w j : ℕ}

/-- The two ways of setting the tolerance: count a word at one
site or use the exponential rate. -/
theorem charge_bounds (hj : 0 < j) :
    max (2/5*stationary j) (1/2*exp (-Spelling.rate*j)) ≤ 249/500*peak j ∧
    4/5*peak j ≤ min (7/10*stationary j) (0.92*exp (-Spelling.rate*j)) := by
  have hp := peak_pos j
  obtain ⟨hl,hu⟩ := density hj
  refine ⟨max_le (by linarith only [hp,hu]) ?_,le_min (by linarith only [hp,hl]) ?_⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Nat.cast_succ]
    linarith only [(Alternation.calibrated_succ i).1,hp]
  linarith only [(Alternation.calibrated j).2]

theorem next_band (j : ℕ) :
    5/4*exp (-Spelling.rate*(j+1:ℝ)) < cutoff j := by
  have hp := exp_pos (-Spelling.rate*j)
  have he := mul_le_mul_of_nonneg_left Alternation.exponent.2 hp.le
  rw [mul_add,mul_one,exp_add]
  linarith only [hp,he,(Alternation.calibrated j).1,(cutoff_bounds j).1]

theorem Steps.exponential (h : N.Steps) (hj : 0 < j)
    (ha : α ∈ Icc (0.92*exp (-Spelling.rate*j)) (5/4*exp (-Spelling.rate*j))) (w : ℕ) :
    N.ExactPrice w α (2*((w:ℝ)+j)) := by
  have hl := (charge_bounds hj).2.trans ((min_le_right ..).trans ha.1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hu := ha.2
  rw [Nat.cast_succ] at hu ⊢
  rw [← add_assoc]
  exact h k _ ⟨hl,hu.trans_lt (next_band k)⟩ w

theorem Steps.frequency (h : N.Steps) (hj : 0 < j)
    (ha : α ∈ Icc (7/10*stationary j) (stationary j)) (ht : α < 1/2) (w : ℕ) :
    N.ExactPrice w α (2*((w:ℝ)+j)) := by
  have hl := (charge_bounds hj).2.trans ((min_le_left ..).trans ha.1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.cast_succ,← add_assoc]
  refine h k _ ⟨hl,?_⟩ w
  rw [cutoff]
  split
  · exact ht
  exact ha.2.trans_lt (Spelling.next_frequency (by omega))

/-- At two or more ones the whole interval, including the frequency
itself, gives exactly the same prices across all instruments. -/
theorem Steps.measured (h : N.Steps) {b : ℕ → Bool} (hb : FromBits b) (hj : 2 ≤ j) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample b j) atTop (𝓝 F) ∧
      ∀ α ∈ Icc (7/10*F) F, ∀ w : ℕ, N.ExactPrice w α (2*((w:ℝ)+j)) := by
  refine ⟨_,Spelling.stationary_pos j,hb.1.1 j,fun _ ha => h.frequency (by omega) ha ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact ha.2.trans_lt ((Spelling.next_frequency (by omega)).trans_le
    ((cutoff_bounds k).1.trans (cutoff_bounds k).2))

theorem Aligned.local_risk (h : N.Aligned v) (hg : N.Guessing)
    (hR : 1 < R) (hj : 0 < j) (hc : 2*((w:ℝ)+j) < c) :
    N.localError R w c ≤ 4/5*peak j :=
  csInf_le ⟨0,fun _ h => h.1.le⟩
    ⟨mul_pos (by norm_num) (peak_pos j),h.guess hg hR hj le_rfl hc⟩

theorem Aligned.measured (h : N.Aligned v) (hg : N.Guessing)
    (ha : N.ComparisonBounds) (hs : N.Bands) {b : ℕ → Bool} (hb : FromBits b)
    (hR : 1 < R) (hj : 0 < j)
    (hc : c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1))) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample b j) atTop (𝓝 F) ∧
      max (2/5*F) (1/2*exp (-Spelling.rate*j)) ≤ N.errorFloor R w c ∧
      N.errorFloor R w c ≤ N.blindError R w c ∧ N.blindError R w c ≤ N.localError R w c ∧
      N.localError R w c ≤ min (7/10*F) (0.92*exp (-Spelling.rate*j)) := by
  obtain ⟨hf,hm,_⟩ := (ha R hR w).2 j hj _ hc
  exact ⟨_,Spelling.stationary_pos j,hb.1.1 j,
    (charge_bounds hj).1.trans (hs R hR w j hj _ hc).1,hf,hm,
    (h.local_risk hg hR hj hc.1).trans (charge_bounds hj).2⟩

end
end Tidal.Letter.Assembly
