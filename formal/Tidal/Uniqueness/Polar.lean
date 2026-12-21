import Tidal.Uniqueness.Damped

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Uniqueness
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t s : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

/-! The Hessian of the reduced energy can be unbounded along a pole.
Instead measure the displacement from the pole by its squared chord.
The singular speed and the singular angular force then cancel. -/

def loss (x u : ℝ) := 1-cos x+u^2

theorem loss_bounds (x u : ℝ) : u^2 ≤ loss x u ∧ loss x u ≤ x^2+u^2 := by
  have hi := sq_le_sq.mpr (abs_sin_le_abs : |sin (x/2)| ≤ |x/2|)
  have hh := cos_two_mul (x/2)
  rw [mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)] at hh
  unfold loss
  constructor
  · linarith only [cos_le_one x]
  linarith only [hi,hh,sin_sq_add_cos_sq (x/2),sq_nonneg x]

theorem chord_factor (s x u z : ℝ) (hz : sin z = 0) (hx : 0 ≤ cos (x-z)) :
    |1-cos z*tanh s| ≤ 2*red s x u := by
  let β := cos z*tanh s
  have hβ : |β| ≤ 1 := by
    unfold β
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one z)).trans (abs_tanh s).le
  have he : cos x*tanh s = β*cos (x-z) := by
    have hc : cos z^2 = 1 := by simpa [hz] using sin_sq_add_cos_sq z
    rw [cos_sub,hz]
    unfold β
    linear_combination -(cos x*tanh s)*hc
  rw [← sq_le_sq₀ (abs_nonneg _) (by have := red_pos s x u; positivity),sq_abs,
    mul_pow,red_sq,he]
  change (1-β)^2 ≤ _
  obtain ⟨h1,h2⟩ := abs_le.mp hβ
  have hi : β*cos (x-z) ≤ (1+β)/2 := by
    rcases le_total 0 β with hp | hn
    · linarith only [mul_le_of_le_one_right hp (cos_le_one (x-z)),h2]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hn hx,h1]
  linarith only [hi,sq_nonneg u,sq_le_sq.mpr (hβ.trans (le_abs_self _))]

def polarError (o : Orbit) (p : ℝ → Plane) (z t : ℝ) :=
  loss (p t 0-z) (vertical o p t)

end
end Tidal.Uniqueness
