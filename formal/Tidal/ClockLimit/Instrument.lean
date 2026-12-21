import Tidal.ClockLimit.Response

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall
open scoped Matrix
open Tides (Mat)

def rate (K : ℝ) (d : Bool) (v : Input) := Preserve.lapse K v.2.2/(body K d v).G

def tide (K : ℝ) (d : Bool) (v : Input) : Mat :=
  let M := Preserve.physical K v.2.2
  if d then Optics.turn (body K d v) M else M

theorem rate_continuous (s : Model) (d : Bool) : Continuous (rate s.K d) :=
  ((Preserve.smooth_lapse s.K).continuous.comp (continuous_snd.comp continuous_snd)).div
    (components s d).1 (fun v => (positive s d v).ne')

theorem axes (s : Model) (d : Bool) : Continuous (fun v => Boost.matrix (body s.K d v)) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := components s d
  have hc : Continuous (fun v => Boost.gain (body s.K d v)) :=
    continuous_const.div (h₀.add continuous_const) (fun v => (add_pos (positive s d v) one_pos).ne')
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Boost.matrix,Boost.spatialPart,Boost.cross,Complex.mk_eq_add_mul_I] <;> fun_prop

theorem tide_continuous (s : Model) (d : Bool) : Continuous (tide s.K d) := by
  have hm : Continuous (fun v : Input => Preserve.physical s.K v.2.2) :=
    continuous_matrix fun i j => (Preserve.smooth_physical s i j).continuous.comp
      (continuous_snd.comp continuous_snd)
  cases d
  · exact hm
  exact ((axes s true).mul hm).mul (axes s true).matrix_transpose

theorem normal (s : Model) (b : Launch) (t : ℝ) :
    rate s.K false (input s false b t) = s.N (t,b.2 0) ∧
    tide s.K false (input s false b t) = s.physical (t,b.2 0) := by
  refine ⟨?_,Preserve.physical_eq s _⟩
  exact div_one _

theorem flight (s : Model) (b : Launch) (t : ℝ) :
    rate s.K true (input s true b t) =
      FreeFall.rate s (track s b.1 b.2) (tangentAt s b.1 b.2) t ∧
    tide s.K true (input s true b t) =
      Optics.turn (tangentAt s b.1 b.2 t) (s.physical (t,track s b.1 b.2 t)) := by
  refine ⟨rfl,congrArg (Optics.turn (tangentAt s b.1 b.2 t)) (Preserve.physical_eq s _)⟩

end
end Tidal.ClockLimit
