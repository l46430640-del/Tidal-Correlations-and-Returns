import Tidal.Meridian.Sheet

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Meridian
noncomputable section
open scoped NNReal

open Real Weighted Tidal.Frame Turn
open scoped ContDiff ENat
variable {s θ κ x w t ν φ n P C J U E : ℝ} {o : Orbit} {k : ℕ}
open AreaWave Amplify
variable {r d : Polar} {l : ℝ}
variable {u B : ℝ} {i : Fin 6}
open Landing

theorem amplitude (ht : o.a ≤ t) :
    |o.p t/o.n t| ≤ Exposure.size o t ∧ |o.j t/o.n t| ≤ Exposure.size o t := by
  rw [Exposure.size,abs_div,abs_div,abs_of_pos (o.npos ht)]
  constructor <;> apply div_le_div_of_nonneg_right _ (o.npos ht).le <;>
    rw [le_sqrt (abs_nonneg _) (by unfold Orbit.e; positivity),sq_abs,Orbit.e]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem wave (ht : o.a ≤ t) (κ θ x : ℝ) (k : ℕ) (hi : 2 ≤ i) :
    Control (step κ (o.s t)) k x (col (arc o κ θ t) i) (2*cost k*Exposure.size o t) := by
  obtain ⟨hh,hz⟩ := direction (o.s t) κ θ x k
  obtain ⟨hp,hj⟩ := amplitude ht
  have h₀ {a : ℝ} (ha : |a| ≤ Exposure.size o t) :=
    mul_le_mul_of_nonneg_right ha (cost_pos k).le
  have hw := (hh.scale (-(o.p t/o.n t))).mono (h₀ ((abs_neg _).trans_le hp))
  have hy := (hz.scale (-(o.j t/o.n t))).mono (h₀ ((abs_neg _).trans_le hj))
  have hu := (hh.scale (-(o.j t/o.n t))).mono (h₀ ((abs_neg _).trans_le hj))
  have hv := (hz.scale (o.p t/o.n t)).mono (h₀ hp)
  rw [mul_comm _ (Exposure.size o t),two_mul,mul_add]
  fin_cases i
  · contradiction
  · contradiction
  · exact hw.add hy
  · exact hw.sub hy
  · exact hu.add hv
  · exact hu.sub hv

theorem light_bounds (ho : Exposure.Regular o) (κ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ≥ o.a, exp (logSpeed o κ t) ≤ B ∧
      exp (logSpeed o κ t)/step κ (o.s t) ≤ B*(1+Exposure.shear o t) := by
  obtain ⟨L,hL,hb⟩ := ho.light
  refine ⟨L+exp (-κ)*L+2,by have := exp_pos (-κ); nlinarith,fun t ht => ?_⟩
  have hx : exp |o.s t| ≤ 1+2*|sinh (o.s t)| := by
    rw [abs_sinh,← cosh_add_sinh]
    linarith [cosh_sub_sinh |o.s t|,exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (o.s t)))]
  have hn := o.npos ht
  have ht' := hb _ ht
  have hs : 0 ≤ exp (-κ)*L := by positivity
  have hu := Exposure.shear_nonneg ht
  have he : exp (logSpeed o κ t) = exp (-κ)*(o.R t/o.n t) := by
    rw [light ht,clock,neg_add,exp_add,o.area_eq ht]; ring
  rw [he]
  constructor
  · linarith only [hL,mul_le_mul_of_nonneg_left ht' (exp_pos (-κ)).le]
  rw [step,exp_sub,div_div_eq_mul_div,mul_assoc,mul_div_cancel_left₀ _ (exp_pos _).ne']
  apply (mul_le_mul_of_nonneg_left hx (div_nonneg (o.rpos ht).le hn.le)).trans
  rw [show o.R t/o.n t*(1+2*|sinh (o.s t)|) = o.R t/o.n t + 2*Exposure.shear o t by
    rw [Exposure.shear,Orbit.j,abs_mul,abs_of_pos (o.rpos ht)]; ring]
  linarith only [ht',hs,mul_nonneg (zero_le_one.trans hL) hu,mul_nonneg hs hu]

end
end Tidal.Meridian
