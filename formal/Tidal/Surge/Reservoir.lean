import Tidal.Poles.Blowup
import Tidal.Horizon.End

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}
open Tidal.Frame
variable {θ : ℝ}

/-- A clock with a uniform consumption rate along every normal. -/
def reserve (o : Orbit) (θ t : ℝ) := lapse o t θ/o.h t

theorem reserve_pos (ht : o.a ≤ t) (θ : ℝ) : 0 < reserve o θ t :=
  div_pos (lapse_pos ht θ) (o.hpos ht)

theorem reserve_sq (ht : o.a ≤ t) (θ : ℝ) :
    reserve o θ t ^ 2 ≤ 2 * o.R t^3*(o.R t+o.h t) := by
  have hh := o.hpos ht
  have hr := o.rpos ht
  have h₁ : reserve o θ t ≤ o.R t^2*root (o.s t) θ := by
    rw [reserve,div_le_iff₀ hh,lapse,mul_right_comm _ (√_)]
    gcongr
    · exact mul_nonneg (sq_nonneg _) (root_pos ..).le
    exact Liouville.phi_le ht
  refine (pow_le_pow_left₀ (reserve_pos ht θ).le h₁ 2).trans ?_
  rw [mul_pow,root_sq]
  have hw : o.R t * cosh (o.s t) ≤ o.R t+o.h t := Liouville.C_upper ht
  have he := mul_le_mul_of_nonneg_left (cone_upper (o.s t) θ) hr.le
  linarith only [mul_le_mul_of_nonneg_left
    (show o.R t*cone (o.s t) θ ≤ 2*(o.R t+o.h t) by linarith only [he,hw])
      (pow_pos hr 3).le]

theorem emptying (o : Orbit) (u : ℝ → ℝ) :
    Tendsto (fun t => reserve o (u t) t) atTop (𝓝 0) := by
  have hr := Liouville.vanishes_R o
  have hu := ((((hr.pow 3).const_mul 2).mul (hr.add o.h_zero))).sqrt
  simp only [zero_pow (by decide : 3 ≠ 0),mul_zero,zero_add,sqrt_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((eventually_ge_atTop o.a).mono fun _ ht => (reserve_pos ht _).le)
    ((eventually_ge_atTop o.a).mono fun _ ht => le_sqrt_of_sq_le (reserve_sq ht _))

theorem inflation (o : Orbit) (u : ℝ → ℝ) :
    Tendsto (fun t => o.h t/lapse o t (u t)) atTop atTop := by
  have h : Tendsto (fun t => reserve o (u t) t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨emptying o u,(eventually_ge_atTop o.a).mono fun _ ht =>
      reserve_pos ht _⟩
  refine h.inv_tendsto_nhdsGT_zero.congr' (Eventually.of_forall fun t => ?_)
  simp [reserve]

theorem depletion (ht : o.a ≤ t) (θ : ℝ) :
    ∃ d, HasDerivAt (reserve o θ) d t ∧ 3/8*lapse o t θ ≤ -d ∧ -d ≤ 3/2*lapse o t θ := by
  have hh := o.hpos ht
  have hd := (dlapse ht θ).div (o.dh ht) hh.ne'
  refine ⟨_, hd, ?_⟩
  have hp : o.p t*tilt (o.s t) θ ≤ |o.p t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (tilt_le ..)
  have he := o.e_lt ht
  unfold Orbit.e at he
  have hq := sq_nonneg (o.h t-2*|o.p t|)
  rw [sub_sq,mul_pow,sq_abs] at hq
  have hb : 3/8*o.h t^2 ≤
      (o.h t+ -o.p t*tilt (o.s t) θ/2)*o.h t-o.j t^2/2 := by
    linarith only [he,hq,mul_le_mul_of_nonneg_left hp hh.le]
  have hn : -(o.p t*tilt (o.s t) θ) ≤ o.h t := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (tilt_le ..)).trans (o.p_lt ht).le
  have hc : (o.h t+ -o.p t*tilt (o.s t) θ/2)*o.h t-o.j t^2/2 ≤ 3/2*o.h t^2 := by
    linarith only [sq_nonneg (o.j t),mul_le_mul_of_nonneg_left hn hh.le]
  simp only [tr,pose,Polar.rates,← neg_div]
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hh)]
    linarith only [mul_le_mul_of_nonneg_right hb (lapse_pos ht θ).le]
  rw [div_le_iff₀ (sq_pos_of_pos hh)]
  linarith only [mul_le_mul_of_nonneg_right hc (lapse_pos ht θ).le]

end
end Tidal.Surge
