import Tidal.Ranging.Point
import Tidal.Transits.Sample

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

open Transits
variable {γ : ℝ → ℝ}

def observed (a : Train) (γ : ℝ → ℝ) (i : ℕ) (t : ℝ) :=
  t = hit a γ false i ∨ 1/2 < a.r i ∧ t ∈ strip a γ i

theorem sites (ha : Controlled a C) (h : Path a.o γ δ) :
    ∀ᶠ i in atTop, ∀ t, observed a γ i t →
      ∃ p : Point C δ, p.a = a ∧ p.j = i ∧ p.t = t ∧ p.θ = γ t := by
  filter_upwards [spans h ha,localize ha h] with i hi hh t ht
  have hp := hi.negative
  have hl := hh _ hp.1 (.inl hp.2)
  rcases ht with rfl|⟨hr,ht⟩
  · exact ⟨⟨⟨a,i,ha,_,_,hp.1,hi.stays _ hp.1⟩,hl,hi.initial.1,hi.initial.2⟩,rfl,rfl,rfl,rfl⟩
  obtain ⟨hz,hs⟩ := hi.sandwich hr ht
  refine ⟨⟨⟨a,i,ha,_,_,holds ht,hi.stays _ (holds ht)⟩,?_,hz,hs⟩,rfl,rfl,rfl,rfl⟩
  have he := hi.positive hr
  have hu := hh _ he.1 (.inr he.2)
  rcases le_total t (a.z i) with hi|hi
  · exact hl.segment (mem_uIcc.mpr (Or.inr ⟨ht.1,hi⟩))
  exact hu.segment (mem_uIcc.mpr (Or.inl ⟨hi,ht.2⟩))

end
end Tidal.Ranging
