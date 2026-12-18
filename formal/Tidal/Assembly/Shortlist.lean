import Tidal.Assembly.Lower

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Crossover
open scoped ENNReal Classical
open Cluster (loss budget)

variable {δ d C σ c b : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {R s : ℕ} {ι : Type} [Finite ι]

def span (ι : Type) (k : ℕ) := Nat.card ι * (2*k+1)

theorem outside (P : ι → ℕ) (r k : ℕ) :
    ∃ j : Fin (span ι k+1), ∀ i, k < ((P i:ℤ)-(↑(r+j.val):ℤ)).natAbs := by
  by_contra! he
  choose f hf using he
  let g (j : Fin (span ι k+1)) : ι × Fin (2*k+1) :=
    (f j,⟨r+j.val+k-P (f j),by have := hf j; omega⟩)
  have hg : Function.Injective g := by
    intro i j hh
    have h₁ : f i = f j := congrArg Prod.fst hh
    have h₂ : r+i.val+k-P (f i) = r+j.val+k-P (f j) :=
      congrArg (fun v => v.2.val) hh
    have hi := hf i
    rw [h₁] at hi h₂
    exact Fin.ext (by have := hf j; omega)
  have h := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fin,Nat.card_prod,Nat.card_fin,span] at h
  omega

abbrev Shortlist (R : ℕ) (c b : ℝ) (ι : Type) :=
  ∀ (ε : ℝ) (n : ℕ), Tape n (Grid.places R (budget c b ε)) →
    Tape n (Grid.places R (budget c b ε)) → ι → ℕ

def omitted (N : Assembly δ d C σ u S) (P : Shortlist R c b ι) (k : ℕ) (l : ℝ) :=
  {ε | ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    let q := N.positions a ε
    ε ∈ N.changes a ∧ N.Splits a ε ∧ q.2 < q.1 ∧
      ∀ z (r : Rider (Data.first d)) (t : Rider (Data.second d))
        (f : Axes (N.west a r)) (g : Axes (N.series a t ε)) i j,
        let X := ((N.model z a).world ε).g
        let F := Tape.signal R q.2 ε (budget c b ε) (f.signal X) i
        let H := Tape.signal R q.2 ε (budget c b ε) (g.signal X) j
        ∀ e, k < ((P ε q.2 F H e:ℤ)-q.1).natAbs}

/-- The amplitude and exact length date are inputs. Even with the
whole calibrated tape, no fixed finite list covers the bit date. -/
theorem Delay.shortlist (h : N.Delay) (hm : MeasurableSet S) (hR : 1 < R)
    (P : Shortlist R c b ι) (hc : c ≤ 2*((s:ℝ)+1)) (k : ℕ) :
    ∀ᵐ l ∂volume.restrict S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (loss s (span ι k)*r) ≤ volume (Ioo 0 r ∩ N.omitted P k l) := by
  let q := span ι k
  obtain ⟨z,t,_,hty,hend,hmass⟩ := Spelling.winner s
  refine Cluster.frequent_loss hm (loss s q) q _ ?_
  intro E he hp v hv
  obtain ⟨n,_,U,hU,J,hJ,l,hl,x,hx⟩ :=
    h 0 t q z hend E he hp (fun _ => univ) (by simp [RightFull]) 0 1 one_pos c
      (by simpa only [hty,Nat.cast_zero,zero_add]) b R hR v hv 0
  rw [hmass,show Cluster.portion (Spelling.peak s) q*U = (q+1:ℝ)*(loss s q*U) by
    unfold loss
    field_simp] at hJ
  refine ⟨U,hU,J,hJ,fun j => (l j).val,hl,?_⟩
  intro ε hε
  obtain ⟨hi,_,_,_,y,hy⟩ := hx ε hε
  let Z := budget c b ε
  obtain ⟨j,hj⟩ := outside (P ε n (Tape.target R n ε Z x) (Tape.target R n ε Z y)) (n+(t+1)) k
  have ht : 0 < U := hU.1
  refine ⟨⟨lt_of_lt_of_le (by positivity) hi.1,hi.2⟩,j,(l j).2,(hy j).step,(hy j).splits,?_⟩
  dsimp only
  rw [(hy j).positions,Nat.add_zero]
  refine ⟨by dsimp only; omega,?_⟩
  intro z r t f g i u
  obtain ⟨hf,hg⟩ := (hy j).signals z r t f g
  dsimp only
  rw [hf.tape i,hg.tape u]
  exact hj

end
end Tidal.Letter.Assembly
