import Tidal.Impulse.Harmonic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f h : ℝ → ℝ}
open Landing
namespace Limit
variable (h₀ : Limit o κ c M) (ht : o.a ≤ t)
include h₀ ht

theorem gain : length o t ≤ M*length o t :=
  le_mul_of_one_le_left (length_pos ht).le h₀.one

theorem cone_bound (θ x : ℝ) : Bound x (length o t) (Impulse.cone o κ θ t) M := by
  have hc : 0 < Impulse.cone o κ θ t x := mul_pos (radius_pos ..) (Frame.cone_pos ..)
  refine ⟨(cone_deriv ht κ θ x).differentiableAt,(abs_of_pos hc).trans_le (h₀.size ht θ x),?_⟩
  rw [(cone_deriv ht κ θ x).deriv,abs_mul]
  exact ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
    (Impulse.energy ht).2).trans (h₀.gain ht)

theorem root_bound (θ x : ℝ) : Bound x (length o t) (root o κ θ t) M := by
  have hp : 0 < polar o κ θ t x := Frame.cone_pos ..
  refine ⟨(root_deriv ht κ θ x).differentiableAt,?_,?_⟩
  · rw [← sq_le_sq₀ (abs_nonneg _) (zero_le_one.trans h₀.one),sq_abs,root,mul_pow,sq_sqrt hp.le,
      pow_two,pow_two,mul_assoc]
    exact mul_le_mul (h₀.radius_le ht) (h₀.size ht θ x)
      (mul_nonneg (radius_pos ..).le hp.le) (zero_le_one.trans h₀.one)
  rw [(root_deriv ht κ θ x).deriv,abs_div,abs_of_pos (two_pos : (0:ℝ)<2),abs_mul]
  have hh := mul_le_of_le_one_right (abs_nonneg (o.j t)) (axial (o.s t) (θ+exp κ*x))
  unfold polar
  linarith only [hh,(Impulse.energy ht).2,h₀.gain ht,length_pos ht]

theorem shear_bound (θ x : ℝ) : Bound x (length o t) (shear o κ c θ t) M := by
  have hd : HasDerivAt (shear o κ c θ t) (o.p t*sin (θ+exp κ*x)) x := by
    apply (((((Collar.angle_deriv θ (exp κ) x).cos.const_mul (o.p t)).const_sub
      (2*o.h t)).div_const (exp κ)).const_add c).congr_deriv
    field_simp
  refine ⟨hd.differentiableAt,?_,?_⟩
  · rw [shear,Landing.potential]
    apply (abs_add_le ..).trans
    apply le_trans _ h₀.potential
    rw [abs_div,abs_of_pos (exp_pos _)]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    apply (abs_sub ..).trans
    rw [abs_of_pos (mul_pos two_pos (o.hpos ht)),abs_mul]
    have hh := (mul_le_of_le_one_right (abs_nonneg (o.p t))
      (abs_cos_le_one (θ+exp κ*x))).trans (o.p_lt ht).le
    linarith only [hh,o.h_le le_rfl ht]
  rw [hd.deriv,abs_mul]
  exact ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
    (Impulse.energy ht).1).trans (h₀.gain ht)

end Limit

end
end Tidal.Impulse
