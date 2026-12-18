import Tidal.Assembly.Buffered
import Tidal.Assembly.SinglePair
import Tidal.Assembly.Tariffs

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section

variable {δ d C σ c α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w : ℕ}

/-- With the amplitude given, these are equalities of the entire sets
of attainable coefficients, including boundary coefficients, for every
nonnegative tolerance. The third test credits a single successful
realization of a prescribed pair of launches. -/
def Equivalent (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ w : ℕ, ∀ α ≥ (0:ℝ),
    N.feasible R w α = N.archived R w id α ∧
    ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
      N.feasible R w α = N.atPair R w r t α

theorem Aligned.equivalent (h : N.Aligned v) (hs : N.Simulation) (he : N.Emulation) :
    N.Equivalent := by
  intro R hR w α hα
  have hi := he.subset (w := w) (α := α) hR
  obtain ⟨r,t⟩ := h.centers
  exact ⟨Subset.antisymm hi ((at_pair r t).trans (hs.subset hR hα r t)),
    fun x y => Subset.antisymm (hi.trans (at_pair x y)) (hs.subset hR hα x y)⟩

theorem Equivalent.cost (he : N.Equivalent) (hR : 1 < R) (ha : 0 ≤ α) (w : ℕ) :
    N.archiveCost R w id α = N.cost R w α ∧
      ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
        sInf (N.atPair R w r t α) = N.cost R w α := by
  have h := he R hR w α ha
  exact ⟨congrArg sInf h.1.symm,fun r t => congrArg sInf (h.2 r t).symm⟩

private theorem same_error {F G : ℝ → Set ℝ} (h : ∀ α ≥ (0:ℝ), F α = G α) (c : ℝ) :
    sInf {α | 0 < α ∧ c ∈ F α} = sInf {α | 0 < α ∧ c ∈ G α} := by
  apply congrArg sInf
  exact Set.ext fun _ => and_congr_right fun hα => by rw [h _ hα.le]

theorem Equivalent.error (he : N.Equivalent) (hR : 1 < R) (w : ℕ) (c : ℝ) :
    N.archiveError R w id c = N.errorFloor R w c ∧
      ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
        sInf {α | 0 < α ∧ c ∈ N.atPair R w r t α} = N.errorFloor R w c :=
  ⟨same_error (F := N.archived R w id) (G := N.feasible R w)
    (fun α ha => (he R hR w α ha).1.symm) c,
   fun r t => same_error (F := N.atPair R w r t) (G := N.feasible R w)
     (fun α ha => ((he R hR w α ha).2 r t).symm) c⟩

end
end Tidal.Letter.Assembly
