import Tidal.Preserve.Sensor
import Tidal.Preserve.Rank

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

def physical (k : ℝ) (u : Data) : Tides.Mat :=
  ((lapse k u:ℂ)^2)⁻¹ • Model.rawMatrix (sensor u)

def value (k : ℝ) (u : Data) := Matrix.trace ((physical k u)^2)

theorem physical_eq (s : Model) (p : Point) :
    physical s.K (read s p) = s.physical p := by
  rw [physical,sensor_eq,Model.physical,s.raw_eq]
  rfl

theorem value_eq (s : Model) (p : Point) : value s.K (read s p) = s.scalar p := by
  rw [value,physical_eq]
  rfl

theorem smooth_physical (s : Model) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun u => physical s.K u i j) := by
  have hn : ContDiff ℝ ∞ (fun u => (lapse s.K u:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (smooth_lapse _)
  exact ((hn.pow 2).inv fun u => pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr (lapse_pos s u).ne')).mul ((Model.smooth_raw i j).comp smooth_sensor)

theorem smooth_value (s : Model) : ContDiff ℝ ∞ (value s.K) := by
  unfold value
  simp only [sq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (smooth_physical s i j).mul (smooth_physical s j i)

theorem observe (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    {H : Data → ℝ} (hh : ContDiff ℝ ∞ H) :
    SmoothLimit atTop (fun n => H ∘ read (change s (hY n))) (H ∘ read s) := by
  have hf := sol s.solution
  have hF := fun n => sol (hY n)
  exact (ha.prolonged hf hF).read s.period (Stability.prolong hf (0,1))
    (fun n => Stability.prolong (hF n) (0,1)) hh

end
end Tidal.Preserve
