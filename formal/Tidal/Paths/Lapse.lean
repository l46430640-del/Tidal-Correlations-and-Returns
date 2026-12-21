import Tidal.Paths.Events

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

def multiplier (θ : ℝ) := 2/|sin θ|

theorem root_compare (t u : ℝ) (hy : sin y ≠ 0) :
    root t u ≤ multiplier y * root t y := by
  have hs := abs_pos.mpr hy
  rw [multiplier,div_mul_eq_mul_div,le_div_iff₀ hs]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_pos two_pos (root_pos t y)).le
  rw [mul_pow,mul_pow,sq_abs,root_sq,root_sq]
  have hv : |sinh t| ≤ cosh t := by
    rw [abs_le]
    constructor <;> linarith only [cosh_sub_sinh t,cosh_add_sinh t,exp_pos t,exp_pos (-t)]
  have hh : cos y*sinh t ≤ |cos y| * cosh t := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have hl : sin y^2 ≤ 2*(1-|cos y|) := by
    nlinarith only [sin_sq_add_cos_sq y,sq_abs (cos y),sq_nonneg (1-|cos y|)]
  have he := mul_le_mul_of_nonneg_right (cone_upper t u) (sq_nonneg (sin y))
  unfold Frame.cone at he ⊢
  linarith only [hh,he,mul_le_mul_of_nonneg_left hl (cosh_pos t).le]

theorem compare (hp : Copy s r t z) (hq : Copy s r t y) (hy : sin (r.angle y) ≠ 0) :
    s.N (r.site t z) ≤ multiplier (r.angle y)*s.N (r.site t y) := by
  apply le_of_mul_le_mul_right _ (mul_pos (r.o.npos hp.1) (r.positive s))
  rw [← mul_assoc,← mul_assoc,hp.lapse,mul_assoc (multiplier ..),
    mul_assoc (multiplier ..),hq.lapse]
  unfold Reference.ell Frame.lapse
  rw [mul_left_comm (multiplier ..)]
  exact mul_le_mul_of_nonneg_left (root_compare _ _ hy) (by positivity)

theorem bound (h : Cylinder s r E J) (hy : y ∈ J) (ho : sin (r.angle y) ≠ 0)
    (hz : z ∈ J) (ht : E < t) (ht' : r.clock r.o.a ≤ t) :
    s.N (t,z) ≤ multiplier (r.angle y)*s.N (t,y) := by
  have hi := compare (h (t,z) ht hz) (h (t,y) ht hy) ho
  dsimp only [Reference.site] at hi
  rwa [Reference.right ht'] at hi

end
end Tidal.Paths
