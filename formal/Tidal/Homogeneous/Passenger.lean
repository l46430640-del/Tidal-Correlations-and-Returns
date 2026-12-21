import Tidal.Homogeneous.Family
import Tidal.Voyage.Circle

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

def bend (g : World) (m : Charge) (t : ℝ) :=
  2*density g t*((m.second-m.first*g.q (0,0))/m.twist)

namespace Branch
variable (h : Branch P g)
include h

theorem ham (m : Charge) (t x r : ℝ) :
    (metric g m).ham (t,x) r = (metric g m).ham (t,0) r := by
  simp only [Form.ham,Form.square,metric,weight,rad,root,shifted,World.twist,
    AreaWave.b,AreaWave.a,AreaWave.l,Quadrature.factor,h.sheet t x,h.uniformF t x,h.shear_zero]

theorem slope_zero (hm : 0 < m.twist) (t x r : ℝ) :
    (metric g m).slope (t,x) r = 0 := by
  have hd := Form.angular_deriv (Pilot.valid h.toSolution hm) t x r
  rw [show (fun y => (metric g m).ham (t,y) r) = fun _ => (metric g m).ham (t,0) r from
    funext (fun y => h.ham m t y r)] at hd
  exact hd.unique (hasDerivAt_const ..)

theorem shift (hm : 0 < m.twist) (t x r : ℝ) :
    HasDerivAt (bend g m) ((metric g m).force (t,x) r) t := by
  rw [Form.force,h.slope_zero hm]
  apply (((h.dn t).const_mul 2).mul_const _).congr_deriv
  have hd : g.density (t,x) = density g t := by
    rw [World.density,World.ell,l,h.sheet]; rfl
  have he : g.twist (t,x) = twist g t := by
    rw [World.twist,b,h.sheet]; rfl
  simp only [metric,hd,he,Homogeneous.charge g t,shifted,h.shear_zero]
  ring

theorem transport (hm : 0 < m.twist) (ht : A ≤ t)
    (hf : ∀ u ∈ Icc A t, Flight (metric g m) γ u) :
    γ t 1-γ A 1 = bend g m t-bend g m A := by
  exact le_antisymm (Turn.deriv_compare ht fun s hs =>
      ⟨_,_,(hf s hs).dmomentum,h.shift hm s _ _,le_rfl⟩)
    (Turn.deriv_compare ht fun s hs => ⟨_,_,h.shift hm s _ _,(hf s hs).dmomentum,le_rfl⟩)

theorem destination (r : Roots g α β) (hm : 0 < m.twist)
    (hf : ∀ t ≥ A, Flight (metric g m) γ t) :
    Tendsto (fun t => γ t 0) atTop (𝓝 (Voyage.position γ)) ∧
    ∀ t ≥ A, |γ t 0 - Voyage.position γ| ≤ β⁻¹*exp (-t) := by
  have hv := Pilot.valid h.toSolution hm
  obtain ⟨L,hL,he⟩ := Horizon.destination (A := A) (f := fun u => γ u 0)
    (Horizon.exponential (inv_pos.mpr r.positive))
    (fun _ ht => (hf _ ht).dposition.continuousAt) fun t ht _ =>
      ⟨_,(hf _ ht).dposition,((Form.travel (hv.positive _) (hv.causal _) _).le.trans
        (h.light r t _))⟩
  rw [Voyage.position,hL.limUnder_eq]
  exact ⟨hL,fun _ ht => (he _ ht).1⟩

end Branch

end
end Tidal.Homogeneous
