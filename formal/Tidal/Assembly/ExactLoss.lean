import Tidal.Assembly.Paired
import Tidal.Assembly.Lower

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Cluster (budget)

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S}

/-- At exact tolerance, every rule fails on at least 49.8 percent
of the extremal word mass along arbitrarily small scales. -/
def ExactLoss (N : Assembly δ d C σ u S) :=
  ∀ (P : Rule) (R : ℕ), 1 < R → ∀ w s : ℕ, ∀ c : ℝ, c ≤ 2*((w:ℝ)+s+1) → ∀ b : ℝ,
    ∀ D : ℝ → Set ℝ, (∀ l ∈ S, RightFull (D l)) →
    ∀ᵐ l ∂volume.restrict S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (249/500*Spelling.peak s*r) ≤ volume (Ioo 0 r ∩ N.failures P R w 0 c b D l)

private theorem two_guesses {g : Fin 2 → ℕ} (hg : g 0 ≠ g 1) (p : Guess) :
    ∃ i, p.hits (g i) 0 ≤ 1/2 := by
  have hu := p.bounded {g 0,g 1}
  rw [Finset.sum_insert (by simpa using hg),Finset.sum_singleton] at hu
  by_contra! hn
  have h (i) : 1/2 < p.mass (g i) := by simpa [Guess.hits] using hn i
  linarith only [hu,h 0,h 1]

theorem Paired.exactLoss (h : N.Paired) (hm : MeasurableSet S) : N.ExactLoss := by
  intro P R hR w s c hc b D hD
  obtain ⟨z,t,_,hty,hend,hmass⟩ := Spelling.winner s
  refine Cluster.frequent_loss hm (249/500*Spelling.peak s) 1 _ ?_
  intro E he hp v hv
  obtain ⟨n,_,U,hU,J,hJ,l,hl,x,hx⟩ :=
    h w t z hend E he hp D (fun _ h => hD _ (he h)) 0 1 one_pos c (by rwa [hty]) b R hR v hv 0
  rw [hmass,show 249/250*Spelling.peak s*U = ((↑(1:ℕ):ℝ)+1)*(249/500*Spelling.peak s*U) by
    push_cast; ring] at hJ
  refine ⟨U,hU,J,hJ,fun j => (l j).val,hl,?_⟩
  intro ε hε
  obtain ⟨hi,_,hd,_,y,g,_,hg,hy⟩ := hx ε hε
  let Z := budget c b ε
  let p := P ε n _ (Tape.target R n ε Z x) (Tape.target R n ε Z y)
  obtain ⟨j,hj⟩ := two_guesses hg p
  have ht : 0 < U := hU.1
  exact ⟨⟨lt_of_lt_of_le (by positivity) hi.1,hi.2⟩,j,hd j,(l j).2,
    (hy j).step,(hy j).uncertain P hj⟩

end
end Tidal.Letter.Assembly
