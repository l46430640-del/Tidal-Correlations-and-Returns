import Tidal.Returns.Traverse
import Tidal.Returns.Maximum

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

open Tidal.Frame Panorama
variable {v m : ℝ}

def Encounter (s : Model) (r : Reference) (w : Train) (i : ℕ) (ψ : ℝ → ℝ) (δ : ℝ) :=
  (∃ t ∈ Ioo (incoming w i) (outgoing w i),
    let y := ψ (r.clock t)
    (∀ u ∈ Transits.zone w i,
      IsLocalMax (length s (ψ (r.clock u))) (r.clock u) ↔ u = t) ∧
    crest s (r.clock t) y ∧ Dominant s (r.site t y) ∧
    ∀ m, Reading s (r.site t y) m → Estimate w i m) ∧
  ∀ m, Estimate w i m →
    |Replica.measure s r w ψ i-Passage.integral (parameter m)| ≤
      (92+52/δ)*exp (-Surge.width w i)

theorem encounter (h : Represents r s.g) (hw : w.o = r.o) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ ψ : ℝ → ℝ, Transits.Travel w i (r.line ψ) δ →
      Encounter s r w i ψ δ := by
  filter_upwards [bands w,uniformly w hd,Transits.uniform w hd,
    Replica.interval w (eventually_gt_atTop r.o.a)] with i hi hm hu ha ψ hp
  obtain ⟨⟨t,ht,ht'⟩,hh⟩ := hu _ hp
  refine ⟨⟨t,ht.location,?_,top h hw (ha _ (Ioo_subset_Icc_self ht.location)) ht⟩,?_⟩
  · intro u hv
    have hn := hm _ (hp.stays _ hv)
    rw [maximum_iff h hw (ha u hv) hn (hi.between hv),(copy h (ha _ hv).le _).axial,← hw]
    exact ht' _ hv
  intro m he
  have hc (t) (ht : t ∈ Transits.zone w i) := copy h (ha _ ht).le (ψ (r.clock t))
  have hv := hh _ he
  rw [Passage.measured,hw] at hv
  rw [Replica.measure,Replica.integral hi.ordered.le hc]
  exact hv

/-- The threshold is uniform over finite causal traversals. No
extension beyond the two endpoints is needed. -/
theorem traversals (h : Represents r s.g) (hw : w.o = r.o) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ γ a b, Traverse s r w i γ a b δ →
      ∃ ψ, Projection r γ a b ψ ∧ Encounter s r w i ψ δ := by
  filter_upwards [bands w,encounter h hw hd] with i hi he γ a b hg
  obtain ⟨ψ,hp⟩ := hg.project hw hi h
  exact ⟨ψ,hp,he _ (hg.travel hw hi hp hd)⟩

end
end Tidal.Returns
