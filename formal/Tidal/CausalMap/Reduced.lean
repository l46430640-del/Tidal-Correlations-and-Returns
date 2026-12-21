import Tidal.CausalMap.Cover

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

theorem return_slice {M N : Space → Space} (h : DeckMap s.P N)
    (hm : ∀ z, (M z).1.1 = z.1.1) (hn : Function.LeftInverse N M) (μ : Plane) :
    Function.LeftInverse (slice N μ) (slice M μ) := by
  intro q
  have hu := congrArg Prod.snd (shape h (M ((μ,q),0))).1
  rw [hn ((μ,q),0)] at hu
  unfold slice
  change q = (N (((M ((μ,q),0)).1.1,(M ((μ,q),0)).1.2),0)).1.2 at hu
  rw [hm] at hu
  exact hu.symm

theorem slice_joint {F : Parameter → Space → Space} (p : Parameter) (μ q : Plane)
    (h : ContinuousAt (Function.uncurry F) (p,((μ,q),0))) :
    ContinuousAt (Function.uncurry (fun p => slice (F p) μ)) (p,q) :=
  (h.comp (x := (p,q)) (f := fun w : Parameter × Plane =>
    (w.1,((μ,w.2),(0:Plane)))) (by fun_prop)).fst.snd

variable (h : Radial s r) (hw : Travel r.o l)
include h

theorem plane (μ : Plane) :
    Family (fun a => Photon.sector a μ)
      (fun p => slice (run s r hw p) μ) (fun p => slice (undo s r hw p) μ) := by
  have ht := cover s r hw h
  refine ⟨fun a => Photon.sector_open a μ,?_,?_,?_,?_,?_,?_,fun p => area s r hw p.1 p.2 μ⟩
  · intro p q
    have he := ht.domain p ((μ,q),0)
    simp only [run,alive,mem_ofPred_eq,conserved] at he
    exact he
  · intro p q hq
    exact congrArg (fun z : Space => z.1.2)
      (ht.fixes p ((μ,q),0) (show ((μ,q),(0:Plane)) ∉ alive p.2 from hq))
  · intro p
    exact return_slice (reverse_deck h hw p.1 p.2) (conserved s r hw p.1 p.2) (ht.undo p) μ
  · intro p
    exact return_slice (deck h hw p.1 p.2) (inverse_conserved s r hw p.1 p.2) (ht.redo p) μ
  · exact fun p q hq => slice_joint p μ q (ht.joint _ _ hq)
  exact fun p q hq => slice_joint p μ q (ht.back _ _ hq)

end
end Tidal.CausalMap
