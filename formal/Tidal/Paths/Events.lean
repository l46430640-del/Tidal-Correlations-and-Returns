import Tidal.Paths.Travel

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

theorem Route.Runs.path (h : γ.Runs s a) (hc : Records.Copies s r (γ.label a))
    (hj : IsCompact J) (ho : ∀ y ∈ J, sin (r.angle y) ≠ 0)
    (hv : ∀ᶠ i in atTop, γ.x i ∈ J) :
    ∃ δ, Transits.Path r.o (r.line (γ.label a)) δ := by
  have hu : ∀ᶠ t in atTop, γ.label a t ∈ J := h.late.eventually hv
  obtain ⟨δ,hd,he⟩ := Records.margin hj ho hu
  exact ⟨δ,hd,r.late.eventually he,h.optical hc⟩

theorem Route.Runs.copies (h : γ.Runs s a) (hc : Cylinder s r E J)
    (hv : ∀ᶠ i in atTop, γ.x i ∈ J) : Records.Copies s r (γ.label a) := by
  filter_upwards [eventually_ge_atTop r.o.a,r.late.eventually (eventually_gt_atTop E),
    r.late.eventually (h.late.eventually hv)] with t ht he hx
  have hh := hc (r.site t (γ.label a (r.clock t))) he hx
  change Copy s r (r.time (r.clock t)) (γ.label a (r.clock t)) at hh
  rwa [Reference.left ht] at hh

/-- The curvature record depends only on the position at each area,
even if the parameter stops and the path has no tangent at the cuts. -/
theorem Route.Runs.record (h : γ.Runs s a) (hc : Cylinder s r E J)
    (hs : Generic.Survey r.o C) (hj : IsCompact J) (ho : ∀ y ∈ J, sin (r.angle y) ≠ 0)
    (hv : ∀ᶠ i in atTop, γ.x i ∈ J) :
    Records.Laws s (γ.label a) .curvature ∧ Records.Sampling s (γ.label a) := by
  have hh := h.copies hc hv
  obtain ⟨δ,hp⟩ := h.path hh hj ho hv
  exact ⟨Records.laws hs hp hh hh.pair,Records.sampling hs hp hh⟩

end
end Tidal.Paths
