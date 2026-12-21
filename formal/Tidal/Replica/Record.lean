import Tidal.Replica.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

open Passage Shadow
variable {γ : ℝ → ℝ} {z : Train} {i : ℕ} {δ : ℝ}

/-- Motion within a radial region, allowed to start on an arbitrary regular slice. -/
structure Path (s : Model) (r : Reference) (z : Train) (γ : ℝ → ℝ) (δ : ℝ) : Prop where
  radial : z.o = r.o
  margin : 0 < δ
  copies : ∀ᶠ t in atTop, Copy s r t (γ (r.clock t))
  away : ∀ᶠ t in atTop, δ ≤ |sin (r.line γ t)|
  causal : ∀ᶠ T in atTop, ∃ v, HasDerivAt γ v T ∧ |v| ≤ AreaWave.a s.g.v (T,γ T)

def measure (s : Model) (r : Reference) (z : Train) (γ : ℝ → ℝ) (i : ℕ) :=
  ∫ T in r.clock (incoming z i)..r.clock (outgoing z i), density s γ T

theorem interval {p : ℝ → Prop} (z : Train) (h : ∀ᶠ t in atTop, p t) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (incoming z i) (outgoing z i), p t := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  have ht := later (f := incoming z) tendsto_id ((bands z).mono fun _ h => h.left.1.arc)
  filter_upwards [ht.eventually (eventually_ge_atTop A)] with i hi t ht using hA t (hi.trans ht.1)

namespace Path
variable (h : Path s r z γ δ)
include h

theorem causal_speed :
    ∀ᶠ t in atTop, ∃ v, HasDerivAt (r.line γ) v t ∧ |v| ≤ z.o.R t := by
  rw [h.radial]
  filter_upwards [h.copies,r.late.eventually h.causal] with t ht hh
  obtain ⟨v,hv,hx⟩ := hh
  exact ht.angular_speed hv hx

theorem integral_eq :
    ∀ᶠ i in atTop, measure s r z γ i = measured z i (r.line γ) := by
  filter_upwards [bands z,interval z h.copies] with i hi hc
  rw [measure,integral hi.ordered.le hc,measured,h.radial]

theorem integrated :
    Tendsto (fun i => measure s r z γ i-Passage.integral (Q z i)) atTop (𝓝 0) := by
  have hv := causal_limit (a := z) (j := id) (u := fun _ => r.line γ) tendsto_id h.margin
    (interval z h.away) (interval z h.causal_speed)
  exact hv.congr' (h.integral_eq.mono fun i hi => congrArg (·-Passage.integral (Q z i)) hi.symm)

end Path

end
end Tidal.Replica
