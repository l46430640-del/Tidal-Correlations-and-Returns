import Tidal.Returns.Projection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Paths
variable {γ : Route} {R : ℝ → ℝ} {J D : Set ℝ}

open Passage Shadow
variable {w : Train} {i : ℕ} {d q δ j k : ℝ} {ψ : ℝ → ℝ}

structure Traverse (s : Model) (r : Reference) (w : Train) (i : ℕ)
    (γ : Route) (a b δ : ℝ) : Prop where
  causal : γ.Causal s a b
  entry : γ.T a = r.clock (incoming w i)
  exit : γ.T b = r.clock (outgoing w i)
  margin : ∀ j ∈ Icc a b, δ ≤ |sin (r.angle (γ.x j))|

namespace Traverse
variable (hg : Traverse s r w i γ a b δ) (hw : w.o = r.o) (hi : Band w i)
include hg hw hi

theorem span (ht : t ∈ Transits.zone w i) :
    r.clock t ∈ Icc (γ.T a) (γ.T b) := by
  rw [hg.entry,hg.exit]
  have ha : r.o.a ≤ incoming w i := hw ▸ hi.left.1.active
  exact ⟨r.order.monotoneOn ha (ha.trans ht.1) ht.1,
    r.order.monotoneOn (ha.trans ht.1) (ha.trans hi.ordered.le) ht.2⟩

theorem project (h : Represents r s.g) : ∃ ψ, Projection r γ a b ψ :=
  projection h hg.causal (by
    rw [hg.entry]
    have he : r.o.a ≤ incoming w i := hw ▸ hi.left.1.active
    exact r.order.monotoneOn self_mem_Ici he he)

theorem travel (hp : Projection r γ a b ψ) (hd : 0 < δ) :
    Transits.Travel w i (r.line ψ) δ := by
  have he (t) (ht : t ∈ Transits.zone w i) : r.o.a ≤ t := hw ▸ (hi.between ht).active
  refine ⟨hd,?_,?_,?_⟩
  · intro t ht
    have hc := hg.causal.time.continuousOn
    rw [uIcc_of_le hg.causal.order] at hc
    obtain ⟨u,hu,hv⟩ := intermediate_value_Icc hg.causal.order hc (hg.span hw hi ht)
    rw [Reference.line,← hv,hp.agrees _ hu]
    exact hg.margin u hu
  · exact r.continuous.comp_continuousOn
      (hp.continuous.comp (fun t ht => (Reference.clock_diff (he t ht)).continuousAt.continuousWithinAt)
        (fun _ ht => hg.span hw hi ht))
  intro t ht u hu htu
  have hh := hp.motion _ (hg.span hw hi ht) _ (hg.span hw hi hu)
    (r.order.monotoneOn (he _ ht) (he _ hu) htu)
  rw [light_epoch,light_epoch,← sub_div,le_div_iff₀ (exp_pos _),mul_comm] at hh
  rw [Reference.line,Reference.line,Reference.angle,Reference.angle,add_sub_add_left_eq_sub,
    ← mul_sub,abs_mul,abs_of_pos (exp_pos _),hw]
  exact hh

end Traverse

end
end Tidal.Returns
