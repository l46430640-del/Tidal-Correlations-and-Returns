import Tidal.Assembly.Allowance

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Spelling (peak peak_pos)

variable {δ d C σ α z : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w j : ℕ}

/-- The same open half-line, from one current pair on the due round
to a full archive, the change and a prescribed pair of launches. -/
def ExactPrice (N : Assembly δ d C σ u S) (w : ℕ) (α z : ℝ) :=
  ∀ R : ℕ, 1 < R →
    N.feasible R w α = Ioi z ∧ N.independent R w α = Ioi z ∧ N.blind R w α = Ioi z ∧
      (∀ info : ℝ → ℝ, N.archived R w info α = Ioi z) ∧
      ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)), N.atPair R w r t α = Ioi z

theorem ExactPrice.costs (h : N.ExactPrice w α z) (hR : 1 < R) :
    N.cost R w α = z ∧ N.localCost R w α = z ∧ N.blindCost R w α = z ∧
      (∀ info : ℝ → ℝ, N.archiveCost R w info α = z) ∧
      ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)), sInf (N.atPair R w r t α) = z := by
  obtain ⟨hf,hi,hb,ha,hp⟩ := h R hR
  simp only [cost,localCost,blindCost,archiveCost,hf,hi,hb,ha,hp,csInf_Ioi,and_self,implies_true]

theorem Equivalent.exactPrice (he : N.Equivalent) (hα : 0 ≤ α)
    (lo' : ∀ R, 1 < R → N.feasible R w α ⊆ Ioi z)
    (hi' : ∀ R, 1 < R → Ioi z ⊆ N.independent R w α) : N.ExactPrice w α z := by
  intro R hR
  let I := Ioi z
  have lo := lo' R hR
  have hi := hi' R hR
  obtain ⟨hf,hs⟩ := he R hR w α hα
  have ha' (info : ℝ → ℝ) : N.archived R w info α ⊆ I :=
    disclose.trans (hf ▸ lo)
  have hb : N.blind R w α ⊆ I := to_archive.trans (ha' id)
  have eq := lo.antisymm (hi.trans (independent_subset hR))
  exact ⟨eq,(to_blind.trans hb).antisymm hi,hb.antisymm (hi.trans to_blind),
    fun info => (ha' info).antisymm (hi.trans (to_blind.trans to_archive)),
    fun r t => (hs r t).symm.trans eq⟩

/-- The order ambiguity gives exactly one half for the empty word. -/
def cutoff (j : ℕ) : ℝ := if j = 0 then 1/2 else 249/500*peak j

theorem cutoff_bounds (j : ℕ) :
    249/500*peak j ≤ cutoff j ∧ cutoff j ≤ 1/2 := by
  unfold cutoff
  split
  · constructor <;> linarith [Spelling.peak_le j]
  exact ⟨le_rfl,by linarith [Spelling.peak_le j]⟩

/-- The price increases in steps of two on nonempty intervals of
tolerances. The least feasible coefficient does not exist there. -/
def Steps (N : Assembly δ d C σ u S) :=
  ∀ j : ℕ, ∀ α ∈ Ico (4/5*peak (j+1)) (cutoff j),
    ∀ w : ℕ, N.ExactPrice w α (2*((w:ℝ)+j+1))

theorem Aligned.steps (h : N.Aligned v) (hg : N.Guessing) (he : N.Equivalent)
    (hl : N.Obstruction)
    (hd : N.ExactLoss) (hp : 0 < volume S) : N.Steps := by
  intro j α ha w
  have hα := (mul_pos (by norm_num : (0:ℝ) < 4/5) (peak_pos (j+1))).trans_le ha.1
  apply he.exactPrice hα.le
  · intro R hR c hc
    have ht := ha.2
    rw [cutoff] at ht
    change 2*((w:ℝ)+j+1) < c
    split at ht
    next hj =>
      rw [hj,Nat.cast_zero,add_zero]
      exact h.strict hl hp hR ⟨hα,ht⟩ hc
    exact h.surcharge hd hp hR ⟨hα,ht⟩ hc
  intro R hR c hc
  apply h.guess hg hR (Nat.succ_pos j) ha.1
  rw [Nat.cast_succ,← add_assoc]
  exact hc

theorem Steps.interval (h : N.Steps) (j : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1/2 ∧
      ∀ α ∈ Ico a b, ∀ w : ℕ, N.ExactPrice w α (2*((w:ℝ)+j+1)) :=
  ⟨_,_,mul_pos (by norm_num) (peak_pos (j+1)),
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (peak_pos _).le)
      (one_more j)).trans_le (cutoff_bounds j).1,(cutoff_bounds j).2,h j⟩

theorem Steps.fifth (h : N.Steps) (w : ℕ) :
    N.ExactPrice w (1/5) (2*w+4) := by
  rw [show (2*w+4:ℝ) = 2*((w:ℝ)+↑(1:ℕ)+1) by push_cast; ring]
  apply h 1
  constructor
  · change 4/5*peak 2 ≤ 1/5
    linarith only [Spelling.second_peak]
  rw [cutoff,if_neg (by decide),Spelling.first_peak]
  linarith only [Spelling.threshold.1.1]

theorem fifth_bound : 4/5*peak 5 < 1/100 := by
  have hh := (Alternation.calibrated 5).2
  rw [mul_comm (-Spelling.rate),exp_nat_mul] at hh
  have hu := pow_le_pow_left₀ (exp_pos _).le Alternation.exponent.2 5
  linarith only [hh,hu]

theorem Steps.percent (h : N.Steps) (w : ℕ) :
    N.ExactPrice w (1/100) (2*w+10) := by
  rw [show (2*w+10:ℝ) = 2*((w:ℝ)+↑(4:ℕ)+1) by push_cast; ring]
  exact h 4 _ ⟨fifth_bound.le,fourth.trans_le (cutoff_bounds 4).1⟩ w

end
end Tidal.Letter.Assembly
