import Tidal.Assembly.Fork

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Crossover
open Cluster (budget Order)

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {P : DecideFirst} {R s : ℕ} {b c : ℝ} {D : ℝ → Set ℝ}

variable {Q : Scenario}

def wrong (N : Assembly δ d C σ u S) (Q : Scenario) (P : DecideFirst) (R s : ℕ) (c b : ℝ)
    (D : ℝ → Set ℝ) (l : ℝ) :=
  {ε ∈ D l | ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ε ∈ N.changes a ∧ N.Splits a ε ∧
    ∃ n : ℕ, 2*log (m ε) ≤ n ∧ ∃ j, let p := n+s+1
      Q j (n+s) (N.positions a ε).1 (N.positions a ε).2 ∧
      ∀ c₀ (r : Rider (Data.first d)) (t : Rider (Data.second d))
        (f : Axes (N.west a r)) (g : Axes (N.series a t ε)) i k,
        let X := ((N.model c₀ a).world ε).g
        let F := Tape.signal R n ε (budget c b ε) (f.signal X) i
        let G := Tape.signal R n ε (budget c b ε) (g.signal X) k
        (P ε p n _ F G).chance j ≤ 1/2}

abbrev mistakes (N : Assembly δ d C σ u S) := N.wrong earlier

private theorem half (h : N.Binary Q) (hm : MeasurableSet S) (P : DecideFirst)
    (hR : 1 < R) (hc : c ≤ 2*((s:ℝ)+1)) (b : ℝ)
    (hD : ∀ l ∈ S, RightFull (D l)) {α : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᵐ l ∂volume.restrict S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (α*r) ≤ volume (Ioo 0 r ∩ N.wrong Q P R s c b D l) := by
  refine Cluster.frequent_loss hm α 1 _ ?_
  intro E he hp v hv
  obtain ⟨n,_,U,hU,J,hJ,l,hl,x,hx⟩ := h s E he hp D (fun _ h => hD _ (he h))
    0 1 one_pos c hc b R hR v hv α ha 0
  refine ⟨U,hU,J,by rw [Nat.cast_one,one_add_one_eq_two]; exact hJ,fun j => (l j).val,hl,?_⟩
  intro ε hε
  obtain ⟨hi,_,hn,ht⟩ := hx ε hε
  let W := Tape.target R n ε (budget c b ε) x
  let z := P ε (n+s+1) n _ W W
  have hh : ∃ j, z.chance j ≤ 1/2 := by
    by_contra! hu
    linarith only [hu 0,hu 1,z.bounded]
  obtain ⟨j,hj⟩ := hh
  obtain ⟨hd,hq⟩ := ht j
  refine ⟨⟨hi.1,hi.2.le⟩,j,hd,(l j).2,hq.step,hq.splits,n,hn,j,hq.outcome,?_⟩
  intro c₀ r t f g i k
  obtain ⟨hu,hv⟩ := hq.signals c₀ r t f g
  dsimp only
  rw [hu.tape i,hv.tape k]
  exact hj

def Rejects (N : Assembly δ d C σ u S) (Q : Scenario) :=
  ∀ (P : DecideFirst) (R : ℕ), 1 < R → ∀ s : ℕ, ∀ c : ℝ, c ≤ 2*((s:ℝ)+1) → ∀ b : ℝ,
    ∀ D : ℝ → Set ℝ, (∀ l ∈ S, RightFull (D l)) →
    ∀ᵐ l ∂volume.restrict S, ∀ α ∈ Ioo (0:ℝ) (1/2), ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (α*r) ≤ volume (Ioo 0 r ∩ N.wrong Q P R s c b D l)

theorem Binary.rejects (h : N.Binary Q) (hm : MeasurableSet S) : N.Rejects Q := by
  intro P R hR s c hc b D hD
  have hh (q : ℚ) : ∀ᵐ l ∂volume.restrict S, (q:ℝ) ∈ Ioo (0:ℝ) (1/2) →
      ∃ᶠ r in 𝓝[>] (0:ℝ),
        ENNReal.ofReal (q*r) ≤ volume (Ioo 0 r ∩ N.wrong Q P R s c b D l) := by
    by_cases ha : (q:ℝ) ∈ Ioo (0:ℝ) (1/2)
    · exact (half h hm P hR hc b hD ha).mono fun _ hl _ => hl
    exact .of_forall fun _ hq => (ha hq).elim
  filter_upwards [ae_all_iff.mpr hh] with l hl α ha
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha.2
  apply ((hl q ⟨ha.1.trans hq,hq'⟩).and_eventually self_mem_nhdsWithin).mono
  exact fun r hr => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hq.le
    (show 0 < r from hr.2).le)).trans hr.1

/-- Even if told the exact earlier date, a forecaster with s+1 eras of
warning cannot reliably say which of the two records splits first.
The upper density of changes on which its chance is at most 1/2 is
at least 1/2 at almost every fixed rate. -/
def Priority (N : Assembly δ d C σ u S) := N.Rejects earlier

theorem Fork.priority (h : N.Fork) (hm : MeasurableSet S) : N.Priority := Binary.rejects h hm

/-- At the bit date g, distinguish n = g-1 from n > g+k,
using both records through round g-1-w. -/
def Distance (N : Assembly δ d C σ u S) := ∀ k, N.Rejects (Cluster.Across k)

theorem Bracket.distance (h : N.Bracket) (hm : MeasurableSet S) : N.Distance :=
  fun k => (h k).rejects hm

end
end Tidal.Letter.Assembly
