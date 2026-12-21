import Tidal.Returns.Population
import Tidal.Returns.Gap
import Tidal.Returns.Encounter
import Tidal.Returns.Poles
import Tidal.Invariant.Divergence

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

open Zoom (Side)
variable {l : ℕ → ℕ} {σ : Side}

/-- Conclusions at a fixed label in the original metric. -/
def Maxima (s : Model) (z : ℝ) :=
  (∀ᶠ T in atTop, IsLocalMax (length s z) T → crest s T z ∧ Dominant s (T,z)) ∧
  ∀ K c : ℝ, c < 32/(135*√5) → ∃ᶠ T in atTop, crest s T z ∧
    K < Replica.pseudoscalar s (T,z) ∧ c < Replica.left s z T^4*Replica.pseudoscalar s (T,z)

structure Passages (s : Model) (r : Reference) (w : Train) : Prop where
  orbit : w.o = r.o
  crossings : ∀ δ > 0, ∀ᶠ i in atTop, ∀ γ a b, Traverse s r w i γ a b δ →
    ∃ ψ, Projection r γ a b ψ ∧ Encounter s r w i ψ δ
  kasner : ∀ δ > 0, ∀ q > 1, ∃ C D L H : ℝ, 1 ≤ C ∧ 0 < D ∧ 1 ≤ L ∧ 1 ≤ H ∧
    ∀ᶠ i in atTop, Centers s r w i q δ C D L H
  dichotomy : Golden s r w ∨ Separated s r w

structure Behavior (s : Model) (r : Reference) : Prop where
  radial : Represents r s.g
  winds : ∀ T, ∃ d, Circuit.Cycle (fun x => s.scalar (T,x)) s.P d
  rank : Rigidity.Rank univ (fun p => (s.scalar p).re) (fun p => (s.scalar p).im)
  growth : Invariant.Growth s univ
  proper : Invariant.Timed s univ
  lifetime : ∀ x, Tendsto (Replica.elapsed s x) atTop (𝓝 (Replica.stop s x))
  poles : ∀ x, sin (r.angle x) = 0 → Quiet s x
  regular : ∀ x, sin (r.angle x) ≠ 0 → Maxima s x
  passages : ∃ w, Passages s r w
  typical : ∀ C, Generic.Survey r.o C → Statistics s r C

/-- Tidal returns, given just the radial Cauchy record. -/
theorem Initial.behavior (h : Initial s o κ c θ) :
    Behavior s (Returns.base o κ c θ) := by
  have hr := represents h.radial
  obtain ⟨w,hw⟩ := arrangement o
  refine ⟨hr,h.winds,h.independent,Invariant.radial h,Invariant.all_normals h,
    fun x => ((hr.normal (s := s) x).lifetime).1,fun _ => h.poles,?_,?_,fun _ => h.statistics⟩
  · intro x hx
    have hn := hr.normal (s := s) x
    exact ⟨hn.every hx,fun K _ => hn.blowup hx K⟩
  exact ⟨w,hw,fun _ => traversals hr hw,fun _ hd _ => centers hr hw hd,gap hr hw⟩

end
end Tidal.Returns
