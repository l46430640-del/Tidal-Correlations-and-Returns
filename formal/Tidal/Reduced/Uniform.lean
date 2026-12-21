import Tidal.Reduced.Driven
import Tidal.Pilot.Bound

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}
open Horizon

theorem straight (A B x v : ℝ) (hv : 0 < v) :
    Shrinks A B (fun t => x+v*(B-t)) (fun _ => v) := by
  refine ⟨fun t _ => ?_,fun _ _ => hv⟩
  apply ((((hasDerivAt_id' t).const_sub B).const_mul v).const_add x).congr_deriv
  ring

theorem Pulled.unique (h : Pulled P τ σ g) (hp : 0 < P)
    (hc : Continuous σ) (ht : ∀ u, HasDerivAt τ (σ u) u)
    (hG : Solution P' G) (he : ∀ y, full g (A,y) = full G (τ A,y))
    (hs : A ≤ s) (x : ℝ) : full g (s,x) = full G (τ s,x) := by
  let F (p : Point) := |σ p.1| * AreaWave.a g.v p
  have hr : Continuous F :=
    (hc.comp continuous_fst).abs.mul (h.driven.field 0).continuous.rexp
  have hh (u : ℝ) : Function.Periodic (fun y => F (u,y)) P :=
    fun y => congrArg (fun a : AreaWave.State => |σ u| * exp (a 0)) (h.driven.period u y)
  obtain ⟨M,hM,hm⟩ := Pilot.strip_bound hp hr hh A s
  have ht' : Timing A s τ σ := ⟨hc.continuousOn,fun u _ => ht u⟩
  refine agreement (x := x) ht' (straight A s 0 (M+1) (by positivity))
    (sol hG) h.smooth.continuous.continuousOn (fun p _ _ => h.tracks p)
    (fun p hv i => scaled _ i ((hm _ hv.1 _).trans (le_add_of_nonneg_right one_pos.le)))
    (fun y _ => he y) (show (s,x) ∈ _ from ⟨right_mem_Icc.mpr hs,by simp⟩)

theorem global (hd : ∀ x, d.Valid x) (hl : d.move P = d) (hp : 0 < P)
    (hh : ∃ x, 0 < Moor.energy (Moor.data A d) x) :
    ∃ g, Through P A d g := by
  obtain ⟨v,hv⟩ := (Moor.data_ready hd hl hp hh).exists_run A
  obtain ⟨g,hg,_⟩ := Quadrature.extend hd hl hv
  exact ⟨g,hg⟩

theorem through_of_full (h : Solution P g) (he : ∀ x, full g (A,x) = slice A d x) :
    Through P A d g := by
  have hw x := (join_eq ..).mp (he x)
  exact ⟨h,funext fun x => (hw x).1,funext fun x => (hw x).2.1,funext fun x => (hw x).2.2⟩

end
end Tidal.Reduced
