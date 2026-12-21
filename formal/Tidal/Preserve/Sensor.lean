import Tidal.Geometry.Smooth
import Tidal.FreeFall.Interior

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Preserve
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity
open scoped ContDiff Classical
variable {s : Model} {p : Point} {K : Set Point} {Y : ℕ → World}
  {hY : ∀ n, Solution s.P (Y n)}

open Reduced Tidal.Frame FreeFall
open Stability (Levels layer smooth_layer)
abbrev Data := Values (Levels Index)

def waves (u : Values Index) : Fin 4 → ℝ :=
  let v := six u.2
  ![(v 2+v 3)/2,(v 4+v 5)/2,(v 2-v 3)/2,(v 4-v 5)/2]

def twist (u : Data) := exp ((six (old u).2 1 + log 2)/2)

def lapse (k : ℝ) (u : Data) :=
  exp (-u.1.1)*twist u/k * exp (-u.1.1-height (old u).2/2)

def sensor (u : Data) : Endpoint.Probe :=
  (waves (old u),twist u,fun i =>
    speed (old u).2 * response system (0,1) (fun v => waves v i) u)

def read (s : Model) := view (lift (full s.g))

theorem smooth_waves (i : Fin 4) : ContDiff ℝ ∞ (fun u => waves u i) := by
  fin_cases i <;> simp [waves,six] <;> fun_prop

theorem smooth_twist : ContDiff ℝ ∞ twist := by
  unfold twist six old layer
  fun_prop

theorem smooth_lapse (k : ℝ) : ContDiff ℝ ∞ (lapse k) := by
  have ht := smooth_twist
  unfold lapse height old layer
  fun_prop

theorem lapse_pos (s : Model) (u : Data) : 0 < lapse s.K u :=
  mul_pos (div_pos (mul_pos (exp_pos _) (exp_pos _)) s.positive) (exp_pos _)

theorem smooth_sensor : ContDiff ℝ ∞ sensor := by
  have ho : ContDiff ℝ ∞ (old (ι := Index)) :=
    contDiff_fst.prodMk ((smooth_layer 0).comp contDiff_snd)
  have hs : ContDiff ℝ ∞ (fun u : Data => speed (old u).2) := by
    unfold speed six old layer
    fun_prop
  exact ((contDiff_pi.mpr smooth_waves).comp ho).prodMk
    (smooth_twist.prodMk (contDiff_pi.mpr fun i => hs.mul (smooth_response _ _ (smooth_waves i))))

theorem sensor_eq (s : Model) (p : Point) : sensor (read s p) = s.probe p := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  have ha := respond (sol s.solution) (smooth_waves i) (0,1)
  have he := congrFun ha p
  change ang (fun q => Island.waves s.g q.1 q.2 i) p =
    response system (0,1) (fun v => waves v i) (read s p) at he
  have hh := (angular ((s.smooth_rates i).differentiable (by simp) p)).deriv
  change speed (old (read s p)).2 * response system (0,1) (fun v => waves v i) (read s p) =
    AreaWave.a s.g.v p * deriv (fun y => Island.waves s.g p.1 y i) p.2
  rw [← he,← hh]
  rfl

end
end Tidal.Preserve
