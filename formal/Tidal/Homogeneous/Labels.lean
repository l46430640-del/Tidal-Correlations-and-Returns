import Tidal.Homogeneous.Passenger

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}
open Pilot
open Reduced (track)
variable {m : Charge} {hp : 0 < P} {hm : 0 < m.twist} {γ : ℝ → Plane} {p₀ : Plane}

def carried (hg : Solution P g) (hp : 0 < P) (hm : 0 < m.twist) (A : ℝ) (p : Plane) :=
  pair (Voyage.position (track hg hp hm A p)) (p 1)

namespace Branch
variable (h : Branch P g)
include h

theorem lift_at (hp : 0 < P) (hm : 0 < m.twist) (ht : A ≤ t) :
    Lift P (fun p => pair (track h.toSolution hp hm A p t 0) (p 1)) := by
  let f := fun _ : ℝ => bend g m t-bend g m A
  let d := model h.toSolution hp hm
  have he : (fun p => pair (track h.toSolution hp hm A p t 0) (p 1)) =
      Pilot.translate f ∘ d.launch A t := by
    funext p
    have hh := h.transport (γ := fun s => d.launch A s p) hm ht
      (fun s hs => d.flight hs.1 p)
    rw [d.launch_start] at hh
    change pair (d.launch A t p 0) (p 1) =
      pair (d.launch A t p 0) (d.launch A t p 1-(bend g m t-bend g m A))
    rw [← hh,sub_sub_cancel]
  rw [he]
  exact (translate_lift (f := f) measurable_const (fun _ => rfl)).comp (d.lift ht)

theorem lift (r : Roots g α β) (hp : 0 < P) (hm : 0 < m.twist) (A : ℝ) :
    Lift P (carried h.toSolution hp hm A) := by
  apply lift_limit (F := fun n p => pair (track h.toSolution hp hm A p (A+n) 0) (p 1))
  · exact fun _ => h.lift_at hp hm (by simp)
  intro p
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact (h.destination r hm (Voyage.follows h.toSolution hp hm A p)).1.comp
      (tendsto_atTop_add_const_left _ A tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds

theorem labels (r : Roots g α β) (hp : 0 < P) (hm : 0 < m.twist) (A B : ℝ) :
    Voyage.Density P B B (Voyage.label h.toSolution hp hm A) := by
  intro U
  have he := (h.lift r hp hm A).missed hp (J := U) (S := Voyage.range P B)
    (B := B) (fun _ hx => hx.2.1.2)
  apply le_trans (measure_mono _) he
  exact fun _ hx => ⟨hx.1.1,hx.1,_,hx.2⟩

end Branch

end
end Tidal.Homogeneous
