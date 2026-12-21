import Tidal.Paths.Ceiling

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

variable {y z : ℝ} {g : ℝ → ℝ}

def turn (s : Model) (x : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  s.N (t,x)*√(1-(g t)^2)/s.U (t,x)

def lift (x : ℝ) (f : ℝ → ℝ) : Route :=
  ⟨id,fun _ => x,fun T => ∫ t in (0:ℝ)..T, f t,fun _ => 0⟩

theorem turn_cont (s : Model) (x : ℝ) (hf : Continuous f) :
    Continuous (turn s x f) := by
  have hu : Continuous s.U := (s.solution.first.smooth.continuous.div_const 2).rexp
  have hx : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk (continuous_const (y := x))
  exact ((s.smooth_N.continuous.comp hx).mul
    (continuous_const.sub (hf.pow 2)).sqrt).div (hu.comp hx) (fun _ => (s.Upos _).ne')

theorem lift_motion (hf : Continuous f) (x t : ℝ) :
    HasDerivAt (lift x f).y (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter ..) hf.continuousAt

theorem lift_vector (hf : Continuous f) (x t : ℝ) :
    (lift x f).vector t = ⟨1,f t,0,0⟩ := by
  unfold Route.vector
  rw [(lift_motion hf x t).deriv]
  simp [lift]

theorem metric (s : Model) (x : ℝ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let z := (t,x)
    let d : Frame.Vector := ⟨1,s.N z*√(1-v^2)/s.U z,0,0⟩
    s.metric z d d = -(s.N z*v)^2 := by
  have hh := sq_sqrt (show 0 ≤ 1-v^2 by nlinarith)
  simp only [Model.metric,Frame.inner,Model.eval,mul_zero,mul_one,add_zero,
    mul_div_cancel₀ _ (s.Upos _).ne']
  linear_combination (s.N (t,x))^2*hh

end
end Tidal.Paths
