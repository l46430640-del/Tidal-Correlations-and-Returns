import Tidal.Replica.Pullback
import Tidal.Replica.Returns
import Tidal.Panorama.Accuracy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}
open Passage Shadow Panorama
variable {z : Train} {i : ℕ} {γ : ℝ → ℝ} {δ : ℝ}

/-- Either measurement determines an input to the same model.
The tetrad in the second alternative is unconstrained. -/
def Reading (s : Model) (p : Weaver.Point) (b : ℝ) : Prop :=
  b = fromBalance (Optics.balance (s.physical p)) ∨
    ∃ e, Gauge.Ortho e ∧ b = fromInvariant (Passage.quotient (Matrix.trace (s.rest p e ^ 2)))

theorem Copy.infer (h : Copy s r t x) (hr : z.o = r.o)
    (hp : Peak z i t (r.angle x)) (hb : Reading s (r.site t x) b) :
    Estimate z i b := by
  rcases hb with h₁|⟨e,he,h₂⟩
  · rw [h₁,h.normal_ratio,← hr]
    exact (Panorama.measured hp).1
  have hq : Passage.quotient (Matrix.trace (s.rest (r.site t x) e ^ 2)) =
      Passage.quotient (s.scalar (r.site t x)) := by
    rw [Passage.quotient,s.imaginary _ he,s.trace_power _ he,(Gauge.coordinates he _).1]
    rfl
  rw [h₂,hq,h.quotient,← hr]
  exact (Panorama.measured hp).2

theorem Normal.infer (h : Normal s r x) (hr : z.o = r.o) (ha : sin (r.angle x) ≠ 0) :
    ∀ᶠ i in atTop, ∀ b, Reading s (r.site (Zoom.pivot z i (r.angle x)) x) b →
      Estimate z i b := by
  filter_upwards [peaks z ha,(escapes z ha).eventually h] with i hi hc b hb
  exact hc.infer hr hi hb

end
end Tidal.Replica
