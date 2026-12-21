import Tidal.FreeFall.Clocks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis
variable {α : ℝ → ℝ} {v : Velocity}

open Replica
variable {z : Reference} {C τ : ℝ} {w : Turn.Orbit}

theorem duration (h : Geodesic s α u) (hs : Generic.Survey z.o C)
    (hc : Records.Copies s z α) : Tendsto (elapsed s α u) atTop (𝓝 (limUnder atTop (elapsed s α u))) ∧
      Records.Scale z (left s α u) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hc.and (z.late.eventually (eventually_ge_atTop s.A)))
  obtain ⟨d,hd,Z,x,J,e⟩ := Chronicles.origin hs A
  have hh (t) (ht : 0 ≤ t) := hA (t+d) (hd.trans (le_add_of_nonneg_left ht))
  have hv := geodesic e.later (z := z) (u := u) (α := α) fun t ht =>
    local_law (h _ (hA t (hd.trans ht)).2) (hA t (hd.trans ht)).1
  let β := Generic.shift d (z.line α)
  let v := Generic.shift d (u ∘ z.clock)
  have he : ∀ t ≥ 0, ∃ b, HasDerivAt (fun a => z.units s*elapsed s α u (z.clock (a+d))) b t ∧
      HasDerivAt (Particle.proper Z.o β v) b t := by
    intro t ht
    refine ⟨_,?_,hv.dproper ht⟩
    have ht' := (once h (hh t ht).1 (hh t ht).2).comp_add_const t d
    rw [Particle.rate,← e.later.lapse ht] at ht'
    exact ht'
  obtain ⟨hl,hq⟩ := seconds he (z.positive s) (Duration.finishes e.control.tail hv).1
  refine ⟨hl,fun τ hτ => ?_⟩
  apply Generic.unshift (t := d)
  apply (Summits.flight_limit e.control.tail (mul_pos (z.positive s) hτ) hv).congr'
  filter_upwards [e.clock,eventually_ge_atTop (0:ℝ)] with t hi ht
  rw [hi,Duration.left,← hq t ht,mul_div_mul_left _ _ (z.positive s).ne']
  rfl

theorem arrival (h : Geodesic s α u) (hs : Generic.Survey z.o C)
    (hc : Records.Copies s z α) (hy : Tendsto α atTop (𝓝 x)) (ha : sin (z.angle x) ≠ 0) :
    Records.Flight s α (left s α u) := by
  have hh : Records.Causal s α := (eventually_ge_atTop s.A).mono fun _ ht => (h _ ht).speed
  obtain ⟨_,hp⟩ := Records.arrived hc hh hy ha
  exact Records.flight hs hp hc (duration h hs hc).2

end
end Tidal.FreeFall
