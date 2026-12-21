import Tidal.Bend.Direction

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

theorem raised (ht : o.a ≤ t) (x : ℝ) :
    o.h t ≤ 2*o.h t-o.p t*cos x ∧ 2*o.h t-o.p t*cos x ≤ 3*o.h t := by
  have hu : |o.p t*cos x| ≤ |o.p t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  exact ⟨by linarith only [o.p_lt ht,(le_abs_self _).trans hu],by linarith only [o.p_lt ht,(neg_le_abs _).trans hu]⟩

/-- The same two lower bounds cover both sides of the resonant line.
At exact resonance the positive memory supplies the entire impulse. -/
theorem charge (g : FinalGauge o c) (hn : m ≠ 0 ∨ k ≠ 0) :
    ∃ d > (0:ℝ), ∀ᶠ t in atTop, ∀ x : ℝ,
      d*o.h t ≤ |k-shear o c t x*m| ∧
      d*mean g t ≤ |2*o.n t*(k-Scattering.offset o c*m)-m*g.memory t x| := by
  let q := k-Scattering.offset o c*m
  have he (t x : ℝ) : k-shear o c t x*m = q-m*(2*o.h t-o.p t*cos x) := by
    unfold q shear Scattering.offset
    ring
  by_cases hd : q = 0
  · have hm : 0 < |m| := abs_pos.mpr (by
      intro hr
      simp [q,hr] at hd
      simp [hr,hd] at hn)
    refine ⟨|m|/2,half_pos hm,?_⟩
    filter_upwards [eventually_ge_atTop o.a] with t ht x
    have hu := (raised ht x).1
    have hl := (Memory.compare g ht x).1
    rw [he,hd,show k-Scattering.offset o c*m = 0 from hd,mul_zero,zero_sub,zero_sub,
      abs_neg,abs_neg,abs_mul,abs_mul,abs_of_pos ((o.hpos ht).trans_le hu),
      abs_of_pos ((half_pos (Memory.positive g ht)).trans_le hl)]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hu hm.le,mul_pos hm (o.hpos ht)],
      by linarith only [mul_le_mul_of_nonneg_left hl hm.le]⟩
  refine ⟨1,one_pos,?_⟩
  filter_upwards [(o.h_zero.const_mul (3+3*|m|)).eventually_le_const
    (by rw [mul_zero]; exact abs_pos.mpr hd),eventually_ge_atTop o.a] with t hv ht x
  obtain ⟨hl,hu⟩ := raised ht x
  rw [one_mul,one_mul,he]
  constructor
  · have hi := abs_sub (q-m*(2*o.h t-o.p t*cos x)) (-(m*(2*o.h t-o.p t*cos x)))
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,abs_of_pos ((o.hpos ht).trans_le hl)] at hi
    linarith only [hi,hv,mul_le_mul_of_nonneg_left hu (abs_nonneg m),o.hpos ht]
  have hf := abs_sub (2*o.n t*q-m*g.memory t x) (-(m*g.memory t x))
  have hp := (half_pos (Memory.positive g ht)).trans_le (Memory.compare g ht x).1
  rw [sub_neg_eq_add,sub_add_cancel,abs_mul,abs_of_pos (mul_pos two_pos (o.npos ht)),
    abs_neg,abs_mul,abs_of_pos hp] at hf
  change mean g t ≤ |2*o.n t*q-m*g.memory t x|
  linarith only [hf,(bounds g ht).2,mul_pos (o.npos ht) (o.hpos ht),mul_le_mul_of_nonneg_left hv (o.npos ht).le,
    mul_le_mul_of_nonneg_left (g.memory_bounds ht x).2 (abs_nonneg m)]

end
end Tidal.Bend
