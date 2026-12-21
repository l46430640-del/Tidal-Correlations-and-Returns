import Tidal.Universal.Labels
import Tidal.Selection.Borel

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

open Turn

def energy (z : State) := ((z 2)^2 + State.j z ^ 2) / State.R z ^ 2

theorem evaluate (ht : o.a ≤ t) : energy (State.chart o t) = o.amp t := by
  rw [energy,State.j,show State.R (State.chart o t) = o.R t from o.area_eq ht]
  rfl

def cost (κ c : ℝ) (z : State) :=
  1 + State.h z + |c| + (State.R z + 5*State.h z)/exp κ + (exp κ*√(energy z))⁻¹

theorem initial (o : Orbit) (κ c : ℝ) :
    cost κ c (State.chart o o.a) = Impulse.cap o κ c := by
  rw [cost,evaluate le_rfl,Flux.chart_h le_rfl,
    show State.R (State.chart o o.a) = o.R o.a from o.area_eq le_rfl]
  rfl

theorem local_bound {w : ℕ → Orbit} (ht : o.a ≤ t)
    (h : Tendsto (fun n => State.chart (w n) (w n).a) atTop (𝓝 (State.chart o t)))
    (κ c : ℝ) : ∃ C : ℝ, ∀ n, Impulse.cap (w n) κ c ≤ C := by
  have hr : Continuous State.R := by unfold State.R; fun_prop
  have he : Continuous energy := by
    unfold energy State.j State.R
    fun_prop (disch := intros; positivity)
  have h₀ : exp κ * √(energy (State.chart o t)) ≠ 0 :=
    mul_ne_zero (exp_pos _).ne' (sqrt_pos.mpr (by rw [evaluate ht]; exact o.amp_pos ht)).ne'
  have hc : ContinuousAt (cost κ c) (State.chart o t) := by
    have hh := Selection.cont_h
    unfold cost
    fun_prop (disch := first | exact h₀ | positivity)
  obtain ⟨C,hC⟩ := (hc.tendsto.comp h).bddAbove_range
  refine ⟨C,fun n => ?_⟩
  rw [← initial]
  exact hC ⟨n,rfl⟩

end
end Tidal.Universal
