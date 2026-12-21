import Tidal.Invariant.Family

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

open Weaver Geometry Replica
variable {s : Model} {r : Reference} {e : Axis → Boost.Four} {p : Point}

def Timed (s : Model) (J : Set ℝ) :=
  ∃ c > (0:ℝ), ∀ᶠ T in atTop, ∀ x ∈ J, exp (c*√T)*T^8 ≤ reading s T x

open Turn.State

theorem timed {J : Set ℝ} (h : ∀ᶠ t in atTop, ∀ x ∈ J, Copy s r t x) :
    Timed s J := by
  let S : Set (ℝ × State) := {(r.κ,chart r.o r.o.a)}
  have he : ∀ p ∈ S, Flux.Active p.2 := by
    intro p hp
    have hp' : p = (r.κ,chart r.o r.o.a) := hp
    subst p
    show Flux.Active (chart r.o r.o.a)
    unfold Flux.Active j
    rw [show R (chart r.o r.o.a) = r.o.R r.o.a from r.o.area_eq le_rfl]
    exact Surge.positive le_rfl
  obtain ⟨c,hc,_,_,hh⟩ := family (show IsCompact S from isCompact_singleton) he
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  have hu := pow_pos (r.positive s) 4
  refine ⟨c,hc,?_⟩
  filter_upwards [hh _ (inv_pos.mpr hu),r.time_late.eventually (eventually_ge_atTop K),
    eventually_ge_atTop (r.clock r.o.a)] with T hT hk ha x hx
  have hv := (hT s r r.o.a (r.time T) x le_rfl (mem_singleton _)
    (Reference.right ha) (fun u hu' => hK u (hk.trans hu') x hx)).2
  rwa [inv_mul_cancel₀ hu.ne',one_mul] at hv

theorem simultaneous {J : Set ℝ} (hr : Cylinder s r t J) : Timed s J := by
  apply timed (r := r)
  filter_upwards [r.late.eventually (eventually_gt_atTop t),eventually_ge_atTop r.o.a]
    with u hu ha x hx
  have hc : Copy s r (r.time (r.clock u)) x := hr (r.site u x) hu hx
  rwa [Reference.left ha] at hc

theorem all_normals {κ c : ℝ} (h : Returns.Initial s o κ c θ) : Timed s univ :=
  simultaneous ((Returns.represents h.radial).all (s := s))

end
end Tidal.Invariant
