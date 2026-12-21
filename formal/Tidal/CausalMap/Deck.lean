import Tidal.CausalMap.Joint
import Tidal.CausalMap.Massive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.CausalMap
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica
open Pilot (Plane jump Deck)
open Liouville Transport
open Scattering (Space FinalGauge exists_gauge)
open Volterra (Exact Through Trajectory)
open Optical (Travel)
open Photon (alive)
open scoped Classical ContDiff
variable {s : Model} {r : Reference} {a b l t T : ℝ} {u : unitInterval}
  {g : FinalGauge r.o r.offset} {μ q : Plane} {z w : Space}

theorem translate_live (P : ℝ) (k : ℤ) (ξ : Plane) (z : Space) (a : ℝ) :
    translate P k ξ z ∈ alive a ↔ z ∈ alive a := by
  change (a ≠ 0 ∨ z.1.1 ≠ 0 ∨ z.1.2 1+0 ≠ 0) ↔ _
  rw [add_zero]
  rfl

theorem shape {P : ℝ} {F : Space → Space} (hf : DeckMap P F) : Photon.Shape F := by
  intro z
  have hv := hf 0 z.2 (z.1,0)
  have hz : jump P 0 = 0 := by ext i; fin_cases i <;> simp [jump,Pilot.pair]
  unfold translate at hv
  rw [hz,add_zero,zero_add,add_zero] at hv
  change F z = _ at hv
  have hi := congrArg Prod.fst hv
  have hj := congrArg Prod.snd hv
  exact ⟨hi,hj.trans (add_comm ..)⟩

variable (h : Radial s r) (hw : Travel r.o l) (u : unitInterval) (a : ℝ)
include h

theorem deck : DeckMap s.P (forward s r hw u a) := by
  by_cases ha : a ≠ 0
  · exact positive_deck h hw u ha
  push Not at ha
  subst a
  intro k ξ z
  by_cases hz : z ∈ alive 0
  case neg =>
    have hn := mt (translate_live s.P k ξ z 0).mp hz
    rw [fixed s r hw u 0 hn,fixed s r hw u 0 hz]
  have he := (translate_live s.P k ξ z 0).mpr hz
  have hc : Continuous (translate s.P k ξ) := by unfold translate; fun_prop
  apply tendsto_nhds_unique_of_eventuallyEq (vary_mass s r hw u he)
    ((hc.tendsto _).comp (vary_mass s r hw u hz))
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact positive_deck h hw u hb k ξ z

theorem reverse_deck : DeckMap s.P (reverse s r hw u a) := by
  intro k ξ z
  apply (left s r hw u a).injective
  rw [right s r hw u a _,deck h hw u a,right s r hw u a _]

end
end Tidal.CausalMap
