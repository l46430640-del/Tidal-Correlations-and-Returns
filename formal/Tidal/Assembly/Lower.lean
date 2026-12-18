import Tidal.Assembly.Tape
import Tidal.Assembly.Chance
import Tidal.Cluster.Fraction

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Cluster (loss budget)

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S}

/-- Failure on the actual preselected change at a fixed base.
There is no sampling law for the perturbations or the launch data. -/
def failures (N : Assembly δ d C σ u S) (P : Rule) (R w k : ℕ) (c b : ℝ)
    (D : ℝ → Set ℝ) (l : ℝ) :=
  {ε ∈ D l | ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ε ∈ N.changes a ∧ N.Uncertain P R w k (budget c b ε) a ε}

/-- Fix the rule before taking almost every base. There are arbitrarily
small scales with a positive fraction of failures at the *same* base,
even for a randomized rule given the length split w rounds in advance. -/
def Lower (N : Assembly δ d C σ u S) :=
  ∀ (P : Rule) (R : ℕ), 1 < R → ∀ w k s : ℕ, ∀ c : ℝ, c ≤ 2*((w:ℝ)+s+1) → ∀ b : ℝ,
    ∀ D : ℝ → Set ℝ, (∀ l ∈ S, RightFull (D l)) →
    ∀ᵐ l ∂volume.restrict S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (loss s (4*k+1)*r) ≤ volume (Ioo 0 r ∩ N.failures P R w k c b D l)

theorem Delay.lower (h : N.Delay) (hm : MeasurableSet S) : N.Lower := by
  intro P R hR w k s c hc b D hD
  let q := 4*k+1
  obtain ⟨z,t,_,hty,hend,hmass⟩ := Spelling.winner s
  refine Cluster.frequent_loss hm (loss s q) q _ ?_
  intro E he hp v hv
  obtain ⟨n,_,U,hU,J,hJ,l,hl,x,hx⟩ :=
    h w t q z hend E he hp D (fun _ h => hD _ (he h)) 0 1 one_pos c (by rwa [hty]) b R hR v hv 0
  rw [hmass,show Cluster.portion (Spelling.peak s) q*U = (q+1:ℝ)*(loss s q*U) by
    unfold loss
    field_simp] at hJ
  refine ⟨U,hU,J,hJ,fun j => (l j).val,hl,?_⟩
  intro ε hε
  obtain ⟨hi,_,hd,_,y,hy⟩ := hx ε hε
  let Z := budget c b ε
  let p := P ε n _ (Tape.target R n ε Z x) (Tape.target R n ε Z y)
  obtain ⟨j,hj⟩ := Candidate.guesses hy p.mass p.nonneg p.bounded k
  have ht : 0 < U := hU.1
  refine ⟨⟨lt_of_lt_of_le (by positivity) hi.1,hi.2⟩,j,hd j,(l j).2,
    (hy j).step,(hy j).uncertain P ?_⟩
  dsimp only at hj
  rw [(hy j).positions] at hj
  dsimp only at hj
  unfold q at hj
  push_cast at hj
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*k+1+1 by positivity)
  change _ * p.hits (n+w+(t+1)+j.val) k ≤ _
  unfold Guess.hits
  linarith only [hj]

end
end Tidal.Letter.Assembly
