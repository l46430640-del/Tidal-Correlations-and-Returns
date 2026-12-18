import Tidal.Liouville.Lightspeed

open Set Filter Topology Real
namespace Tidal.Duration
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! Bounds for the lapse on the full circle. The product R⁴φ has
logarithmic derivative exactly -2H; this gives the lower bound on
proper time by comparison, without estimating a boost integral. -/

variable {o : Orbit} {C t s : ℝ} {a : Mark} {p : ℝ → Plane} {θ : ℝ → ℝ} {u : ℝ → Velocity}

theorem third (h : Tail o C) (ht : o.a ≤ t) : o.h t ≤ 1/3 := by
  have he := (h.rough _ ht).energy
  rw [Flux.chart_h ht] at he
  refine he.trans ?_
  change 4*C/o.T t ≤ _
  rw [div_le_iff₀ (show 0 < o.T t by linarith only [(h.large t ht).1])]
  linarith only [(h.large _ ht).2.1]

theorem n_sq (h : Tail o C) (ht : o.a ≤ t) : o.R t ≤ o.n t^2 := by
  have he := h.speed ht
  have hr := o.rpos ht
  have hn := o.npos ht
  have hp : exp (-(o.T t/2))^2 = o.R t := by
    rw [sq,← exp_add,← o.area_eq ht]
    congr 1
    ring
  have hs := pow_le_pow_left₀ hr.le he 2
  rw [mul_pow,hp] at hs
  exact le_of_mul_le_mul_right (by rwa [← sq (o.R t)]) hr

theorem base_sq (ht : o.a ≤ t) (x : ℝ) :
    base o t x^2 = o.R t*o.φ t*(back o t).F x := by
  simp only [base,mul_pow,sq_sqrt (o.φpos ht).le,root_sq,Sky.F,back]
  ring

theorem base_le (h : Tail o C) (ht : o.a ≤ t) (x : ℝ) :
    base o t x ≤ o.n t := by
  have hp : o.φ t ≤ (1/3:ℝ)^2 := (sqrt_le_iff.mp ((phi_le ht).trans (third h ht))).2
  have hr := o.rpos ht
  have hf := F_pos x (back_good ht)
  have hφ := o.φpos ht
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (o.npos ht).le
  rw [base_sq ht]
  calc
    _ ≤ o.n t^2*(1/3:ℝ)^2*3 := by gcongr; exact n_sq h ht; exact F_three h ht x
    _ ≤ _ := by nlinarith [sq_nonneg (o.n t)]

theorem lapse_le (h : Tail o C) (ht : o.a ≤ t) (x : ℝ) :
    lapse o t x ≤ o.n t*o.R t := by
  rw [← light,mul_comm]
  exact mul_le_mul_of_nonneg_right (base_le h ht x) (o.rpos ht).le

theorem cone_min (h : Tail o C) (ht : o.a ≤ t) (x : ℝ) :
    o.R t ≤ 3*cone (o.s t) x := by
  rw [← div_le_iff₀ (cone_pos ..),← bend_eq]
  change (back o t).C-tilt (o.s t) x*o.j t ≤ 3
  have he := neg_le_abs (tilt (o.s t) x*o.j t)
  rw [abs_mul] at he
  linarith only [he,mul_le_of_le_one_left (abs_nonneg (o.j t)) (tilt_le (o.s t) x),
    C_upper ht,o.j_lt ht,R_le_one h ht,h.energy _ ht]

def lower (o : Orbit) (t : ℝ) := o.R t^4*o.φ t

theorem lower_pos (ht : o.a ≤ t) : 0 < lower o t :=
  mul_pos (pow_pos (o.rpos ht) _) (o.φpos ht)

theorem dlower (ht : o.a ≤ t) : HasDerivAt (lower o) (-(2*o.h t*lower o t)) t := by
  convert! (((o.flow _ ht).hR.pow 4).mul (o.flow _ ht).hφ) using 1
  simp only [lower,Orbit.h,Pi.pow_apply]
  ring

theorem lower_le (h : Tail o C) (ht : o.a ≤ t) (x : ℝ) :
    lower o t ≤ 3*(lapse o t x*base o t x) := by
  rw [← light,mul_assoc,← sq,base_sq ht,Sky.F,lower]
  have he := mul_le_mul_of_nonneg_left (cone_min h ht x)
    (mul_pos (pow_pos (o.rpos ht) 3) (o.φpos ht)).le
  simp only [back]
  linarith only [he]

theorem lower_zero (h : Tail o C) : Tendsto (lower o) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes_R o)
    ((eventually_ge_atTop o.a).mono fun _ ht => (lower_pos ht).le) ?_
  filter_upwards [eventually_ge_atTop o.a] with t ht
  exact (mul_le_of_le_one_right (pow_pos (o.rpos ht) 4).le
    (by simpa using (sqrt_le_iff.mp ((phi_le ht).trans (h.energy _ ht))).2)).trans
    (pow_le_of_le_one (o.rpos ht).le (R_le_one h ht) (by decide))

end
end Tidal.Duration
