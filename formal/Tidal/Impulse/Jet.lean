import Tidal.Pilot.Metric

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f h : ℝ → ℝ}

/-- A first derivative estimate with the fast scale factored out. -/
structure Bound (x S : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  size : |f x| ≤ A
  slope : |deriv f x| ≤ A*S

def expBound (A : ℝ) := exp A*(1+A)

namespace Bound
variable (hf : Bound x S f A)
include hf

theorem nonneg : 0 ≤ A := (abs_nonneg _).trans hf.size

theorem mono (hs : 0 ≤ S) (ha : A ≤ B) : Bound x S f B :=
  ⟨hf.diff,hf.size.trans ha,hf.slope.trans (mul_le_mul_of_nonneg_right ha hs)⟩

omit hf in
theorem const (hs : 0 ≤ S) (ha : |a| ≤ A) : Bound x S (fun _ => a) A :=
  ⟨differentiableAt_const _,ha,by
    rw [deriv_const',abs_zero]; exact mul_nonneg ((abs_nonneg _).trans ha) hs⟩

theorem sub (hh : Bound x S h B) : Bound x S (fun y => f y-h y) (A+B) := by
  refine ⟨hf.diff.sub hh.diff,(abs_sub ..).trans (add_le_add hf.size hh.size),?_⟩
  rw [deriv_fun_sub hf.diff hh.diff,add_mul]
  exact (abs_sub ..).trans (add_le_add hf.slope hh.slope)

theorem add (hh : Bound x S h B) : Bound x S (fun y => f y+h y) (A+B) := by
  refine ⟨hf.diff.add hh.diff,(abs_add_le ..).trans (add_le_add hf.size hh.size),?_⟩
  rw [deriv_fun_add hf.diff hh.diff,add_mul]
  exact (abs_add_le ..).trans (add_le_add hf.slope hh.slope)

theorem half : Bound x S (fun y => f y/2) A := by
  refine ⟨hf.diff.div_const _,?_,?_⟩
  · rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]; linarith only [hf.size,hf.nonneg]
  · rw [deriv_div_const,abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [hf.slope,abs_nonneg (deriv f x)]

theorem mul (hh : Bound x S h B) : Bound x S (fun y => f y*h y) (2*A*B) := by
  have ha := hf.nonneg
  have hb := hh.nonneg
  refine ⟨hf.diff.mul hh.diff,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hf.size hh.size (abs_nonneg _) ha).trans
      (by linarith only [mul_nonneg ha hb])
  rw [deriv_fun_mul hf.diff hh.diff]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul hf.slope hh.size (abs_nonneg _)
    ((abs_nonneg _).trans hf.slope)) (mul_le_mul hf.size hh.slope (abs_nonneg _) ha)).trans
  exact le_of_eq (by ring)

theorem exponential (hs : 0 ≤ S) : Bound x S (fun y => exp (f y)) (expBound A) := by
  have ha := hf.nonneg
  have he := exp_le_exp.mpr ((le_abs_self _).trans hf.size)
  refine ⟨hf.diff.exp,?_,?_⟩
  · rw [abs_of_pos (exp_pos _),expBound]
    exact he.trans (le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right ha))
  rw [deriv_exp hf.diff,abs_mul,abs_of_pos (exp_pos _),expBound]
  exact (mul_le_mul he hf.slope (abs_nonneg _) (exp_pos _).le).trans
    (by linarith only [mul_nonneg (exp_pos A).le hs])

end Bound

end
end Tidal.Impulse
