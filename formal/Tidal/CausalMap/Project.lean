import Tidal.CausalMap.Family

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

open Periods
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E] [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {Ω : ℝ → Set E} {Ψ : ℝ → Set X}
  {F G : Parameter → E → E} {p : Parameter} {x : E}

def descendMap (π₀ : E → X) (F : Parameter → E → E) (p : Parameter) := project π₀ (F p)

theorem project_joint (h : Cell π₀ D δ) (he : ∀ p, Respects δ (F p))
    (hc : ContinuousAt (Function.uncurry F) (p,x)) :
    ContinuousAt (Function.uncurry (descendMap π₀ F)) (p,π₀ x) := by
  let f := Prod.map (id : Parameter → Parameter) π₀
  have ho : IsOpenMap f := IsOpenMap.id.prodMap h.openMap
  have ht : Continuous f := continuous_id.prodMap h.continuous
  have ha : Function.uncurry (descendMap π₀ F) ∘ f = π₀ ∘ Function.uncurry F :=
    funext fun v => h.commutes (he v.1) v.2
  change Tendsto _ (𝓝 (f (p,x))) (𝓝 ((Function.uncurry (descendMap π₀ F) ∘ f) (p,x)))
  rw [← ho.map_nhds_eq (ht.continuousAt (x := (p,x))),tendsto_map'_iff,ha]
  exact h.continuous.continuousAt.comp hc

theorem projected_measurable [BorelSpace X] (h : Cell π₀ D δ)
    (hf : Family Ω F G) (he : ∀ p, Respects δ (F p)) (hΨ : ∀ a, IsOpen (Ψ a))
    (hd : ∀ a x, π₀ x ∈ Ψ a ↔ x ∈ Ω a) (p : Parameter) :
    Measurable (descendMap π₀ F p) := by
  have hc : ContinuousOn (descendMap π₀ F p) (Ψ p.2) := by
    intro y hy
    obtain ⟨x,rfl⟩ := h.onto y
    have hj := project_joint h he (hf.joint p x ((hd _ _).mp hy))
    exact (hj.comp (x := π₀ x) (f := fun w => (p,w)) (by fun_prop)).continuousWithinAt
  have hk : ContinuousOn (descendMap π₀ F p) (Ψ p.2)ᶜ := by
    apply continuousOn_id.congr
    intro y hy
    obtain ⟨x,rfl⟩ := h.onto y
    rw [descendMap,h.commutes (he p),hf.fixes p x (mt (hd _ _).mpr hy)]
    rfl
  simpa only [Set.piecewise_same] using hc.measurable_piecewise hk (hΨ p.2).measurableSet

end
end Tidal.CausalMap
