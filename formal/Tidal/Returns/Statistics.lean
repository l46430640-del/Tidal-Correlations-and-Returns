import Tidal.Returns.Approach
import Tidal.Returns.Axes
import Tidal.Arrivals.Retained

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

open Pilot
variable {M : Bool → ℝ}

def InteriorRates (s : Model) (J : Set ℝ) :=
  Records.Arc s J ∧ FreeFall.Late s J ∧
  (∀ a γ, Route.Runs γ s a → (∀ᶠ i in atTop, γ.x i ∈ J) → Observations s γ a) ∧
  ∀ᶠ T in atTop, ∀ a γ, Route.Runs γ s a → T ≤ γ.T a → γ.x a ∈ J → Observations s γ a

def Ordinary (s : Model) (z : ℝ) :=
  Records.Returns s z ∧ ∀ ρ ∈ Icc (0:ℝ) 1,
    ∃ a γ, Timelike γ s a ∧ γ.T = id ∧ γ.x = (fun _ => z) ∧ Rates s a γ ρ

structure Statistics (s : Model) (r : Reference) (C : ℝ) : Prop where
  normal : ∀ x, sin (r.angle x) ≠ 0 → Ordinary s x
  arc : ∀ J, IsCompact J → Clear r J → InteriorRates s J
  flights : ∀ μ : Plane, ∀ᵐ q ∂volume, FreeFall.Oscillates s μ q
  poles : ∀ M, (∀ i, 0 < M i) → PolarLaw s r C (positions r.κ r.θ) M
  endpoints : ∃ R, Horizon.Remaining R (Reduced.rays s.g) ∧
    ∀ a γ, Route.Runs γ s a → ∃ x, Tendsto γ.x atTop (𝓝 x) ∧
      (∀ i ≥ a, |γ.x i-x| ≤ R (γ.T i)) ∧ (sin (r.angle x) ≠ 0 → Observations s γ a)

theorem Initial.statistics (h : Initial s o κ c θ) (hs : Generic.Survey o C) :
    Statistics s (Returns.base o κ c θ) C := by
  let r := Returns.base o κ c θ
  have hh : Represents r s.g := represents h.radial
  have ht : Generic.Survey r.o C := hs
  obtain ⟨R,hr⟩ := h.radial.travel (Exposure.regular hs)
  refine ⟨fun x hx => ⟨Records.normal ht hx (hh.normal x),
    fun _ hp => achieves (hh.normal x) hx ht hp⟩,?_,?_,fun _ => h.axes hs, R,hr,?_⟩
  · intro J hj ha
    obtain ⟨D,hd,ho,d,hp,he⟩ := extend hj ha
    have hf : Insertion.From s.A s.g s.g D :=
      fun _ _ _ _ => .of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩
    refine ⟨Records.arc (restrict hh J) ht hj ha,FreeFall.late hh ht hf hd ho hp he,
      fun _ _ hg => observe hh ht hg hj ha,?_⟩
    filter_upwards [hr.limit.eventually (gt_mem_nhds hp)] with T hT a γ hg ha hx
    apply observe hh ht hg hd ho
    filter_upwards [eventually_ge_atTop a] with i hi
    exact he _ hx _ ((distance h hr (hg.past _ hi)).trans
      (((sub_le_self _ (hr.pos _).le).trans (hr.dec.antitone ha)).trans hT.le))
  · intro μ
    have hv : Prescription.Regular s.P s.A s.g := ⟨o,κ,c,θ,C,h.radial,hs,h.time⟩
    filter_upwards [Arrivals.geodesics s hv μ] with q hq
    exact hq (.of_forall fun _ => .of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩)
  intro a γ hg
  obtain ⟨x,hx,hy⟩ := endpoint h hr hg
  exact ⟨x,hx,hy,remote hh ht hg hx⟩

end
end Tidal.Returns
