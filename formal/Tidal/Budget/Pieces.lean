import Tidal.Budget.Buffer
import Tidal.Streak.Direction
import Tidal.Watch.Uniform

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover

/-- One restriction for the block bounds, independent of the requested
precision, lead time and probability of failure. -/
def Piece (x : ℝ) (Y : ℝ → ℝ) (D : Set ℝ) :=
  ∃ S, x ∈ S ∧ (∀ ε ∈ D, Y ε ∈ S) ∧ Margin S

variable {u : Flux.Base} {C σ : ℝ} {S : Set ℝ}

theorem pieces (h : Selection.Family C σ u) (hs : S ⊆ Selection.selected C σ u)
    (hm : MeasurableSet S) :
    ∀ᵐ l ∂volume.restrict S, ∀ D, MeasurableSet D → RightFull D →
      ∃ U ⊆ D, MeasurableSet U ∧ RightFull U ∧
        Piece (Selection.record u l) (fun ε => Selection.record u (l+ε)) U := by
  obtain ⟨V,hv,hp,ha⟩ := cover
  let E := fun i => S ∩ Selection.record u ⁻¹' V i
  have he (i) : MeasurableSet (E i) := hm.inter (Selection.measurable_record u (hv i))
  have ht (i) := (ae_restrict_iff' (he i)).mp
    (right_fibres (P := fun _ _ => True) (he i) (by simp))
  filter_upwards [ae_restrict_mem hm,(Watch.restrict h.fiber hs hm).pull ha,
    ae_restrict_of_ae (ae_all_iff.mpr ht)] with l hl hu hh D hD hd
  obtain ⟨i,hi⟩ := hu
  obtain ⟨_,U,hU,_,hr,h⟩ := hh i ⟨hl,hi⟩
  exact ⟨D ∩ U,inter_subset_left,hD.inter hU,Streak.full_inter hd hr,V i,hi,
    fun _ he => (h _ he.2).1.2,hp i⟩

end
end Tidal.Budget
