import Tidal.Returns.Statistics
import Tidal.Slices.Fixed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

variable {b : Marked.Base}

theorem realize (o : Orbit) (c θ : ℝ) (hp : exp κ*P = 2*π)
    (hk : 0 < K) (hb : Regularity.Start P b) :
    ∃ s : Model, s.P = P ∧ s.K = K ∧ s.b = b ∧ Initial s o κ c θ := by
  obtain ⟨g,hg⟩ := Reduced.radial hp o c θ
  exact ⟨⟨P,Landing.clock o κ o.a,K,b,g,Reduced.period_pos hp,hk,hb,hg.toSolution⟩,
    rfl,rfl,rfl,hp,rfl,hg.slices _ le_rfl⟩

/-- The exceptional set is independent of the phase, additive
potential, twist constant and initial connection. -/
structure Sample (A κ : ℝ) (x : State) : Prop where
  time : x 0 + κ = A
  exists_orbit : ∃ o : Orbit, o.a = 0 ∧ chart o 0 = x
  typical : ∃ C ≥ 1, ∀ o : Orbit, o.a = 0 → chart o 0 = x →
    Generic.Survey o C ∧ ∀ s c θ, Initial s o κ c θ →
      s.A = A ∧ Statistics s (Returns.base o κ c θ) C

theorem sample (ht : x 0 + κ = A) (he : ∃ o : Orbit, o.a = 0 ∧ chart o 0 = x)
    (hc : 1 ≤ C) (hs : ∀ o : Orbit, o.a = 0 → chart o 0 = x → Generic.Survey o C) :
    Sample A κ x := by
  refine ⟨ht,he,C,hc,fun o h₀ hx => ⟨hs o h₀ hx,fun s c θ h =>
    ⟨?_,h.statistics (hs o h₀ hx)⟩⟩⟩
  rw [← h.time,h₀,← ht,← hx]
  rfl

theorem population (A κ : ℝ) :
    ∀ᵐ v : Flux.Screen ∂volume, 0 < v 2 → Sample A κ (Generic.initial (A-κ) v) := by
  filter_upwards [Generic.radial (A-κ)] with v hv hp
  obtain ⟨ho,C,hC,hs⟩ := hv hp
  exact sample (sub_add_cancel ..) ho hC hs

theorem crossing (A κ : ℝ) :
    ∀ᵐ v : Ribbon.Datum ∂volume, 0 < v 1 → Sample A κ (Ribbon.launch (A-κ) v) := by
  filter_upwards [Slices.radial (A-κ)] with v hv hp
  have hh := hv hp 0
  have h₀ : ∀ y, Ribbon.shift 0 y = y := by
    intro y
    ext i
    fin_cases i <;> simp [Ribbon.shift]
  rw [h₀] at hh
  obtain ⟨ho,C,hC,hs⟩ := hh
  exact sample (sub_add_cancel ..) ho hC hs

end
end Tidal.Returns
