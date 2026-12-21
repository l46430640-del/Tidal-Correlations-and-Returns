import Tidal.ClockLimit.Read

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall Preserve Reduced
open scoped Matrix
open Tides (Mat)

abbrev Input := Plane × ℝ × Preserve.Data

/-- Initial momenta, current horizontal momentum, and the first spatial jet
are enough to read the clock and both tidal tensors. -/
def input (s : Model) (d : Bool) (b : Launch) (t : ℝ) : Input :=
  (b.1,step s d b t 1,read s (t,step s d b t 0))

def rest : Velocity := ⟨1,0,0,0⟩

def body (K : ℝ) (d : Bool) (v : Input) : Velocity :=
  let u := v.2.2
  let z := (old u).2
  let l := lapse K u
  let w := exp (-u.1.1)*twist u/K
  if d then
    ⟨mass K (v.1,v.2.1,old u)/l,
      w*(v.1 0*exp (-(u.1.1+height z)))/l,
      w*(v.1 1-v.1 0*shear z)/l,
      speed z*v.2.1/l⟩
  else rest

theorem read_velocity (s : Model) (b : Launch) (t : ℝ) :
    body s.K true (input s true b t) = tangentAt s b.1 b.2 t := rfl

theorem rest_unit : rest.unit := by norm_num [rest,Velocity.unit]

theorem valid (s : Model) (d : Bool) (b : Launch) (t : ℝ) :
    (body s.K d (input s d b t)).unit := by
  cases d
  · exact rest_unit
  rw [read_velocity]
  exact FreeFall.boost ..

theorem positive (s : Model) (d : Bool) (v : Input) : 0 < (body s.K d v).G := by
  cases d
  · exact one_pos
  apply div_pos _ (lapse_pos s v.2.2)
  apply Real.sqrt_pos_of_pos
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (lapse_pos s v.2.2)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

theorem components (s : Model) (d : Bool) :
    Continuous (fun v : Input => (body s.K d v).G) ∧
    Continuous (fun v : Input => (body s.K d v).x) ∧
    Continuous (fun v : Input => (body s.K d v).y) ∧
    Continuous (fun v : Input => (body s.K d v).b) := by
  cases d
  · exact ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩
  have ho : Continuous (fun v : Input => old v.2.2) := by unfold old Stability.layer; fun_prop
  have hl : Continuous (fun v : Input => lapse s.K v.2.2) :=
    (smooth_lapse s.K).continuous.comp (continuous_snd.comp continuous_snd)
  have hw := smooth_twist.continuous
  have hm := (smooth_mass s.positive).continuous
  have hf : ∀ v : Input, lapse s.K v.2.2 ≠ 0 := fun _ => (lapse_pos s _).ne'
  simp only [body,if_true]
  refine ⟨(hm.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk ho))).div hl hf,?_,?_,?_⟩ <;>
    apply Continuous.div₀ _ hl hf <;>
    (try simp only [height,speed,shear,six,old,Stability.layer]) <;> fun_prop

end
end Tidal.ClockLimit
