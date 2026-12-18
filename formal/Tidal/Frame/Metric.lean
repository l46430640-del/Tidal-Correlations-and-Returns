import Tidal.Frame.Transport

open Set Filter Topology Real
namespace Tidal.Frame
noncomputable section
open Turn
open scoped Classical

/-! Reconstruct the metric with K = 1. We use lambda as coordinate
time and angle as quotient coordinate. These coefficients give
L = n N, the two orbit lengths U and V, transverse length b, and
the shear Q. The spatially constant part of Q at launch is free. -/

def root (s θ : ℝ) := √(cone s θ)
def lapse (o : Orbit) (t θ : ℝ) := (o.R t)^2 * √(o.φ t) * root (o.s t) θ
def U (o : Orbit) (t θ : ℝ) := 1 / root (o.s t) θ
def V (o : Orbit) (t θ : ℝ) := o.R t * root (o.s t) θ
def base (o : Orbit) (t θ : ℝ) := o.R t * √(o.φ t) * root (o.s t) θ
def shear (o : Orbit) (c t θ : ℝ) := c + 2*(o.h t-o.h o.a) - o.p t*cos θ

theorem root_pos (s θ : ℝ) : 0 < root s θ := sqrt_pos.mpr (cone_pos ..)
theorem root_sq (s θ : ℝ) : root s θ^2 = cone s θ := sq_sqrt (cone_pos ..).le

variable {o : Orbit} {t : ℝ}

theorem lapse_pos (ht : o.a ≤ t) (θ : ℝ) : 0 < lapse o t θ :=
  mul_pos (mul_pos (pow_pos (o.rpos ht) _) (sqrt_pos.mpr (o.φpos ht))) (root_pos ..)
theorem U_pos (o : Orbit) (t θ : ℝ) : 0 < U o t θ := one_div_pos.mpr (root_pos ..)
theorem V_pos (ht : o.a ≤ t) (θ : ℝ) : 0 < V o t θ := mul_pos (o.rpos ht) (root_pos ..)
theorem base_pos (ht : o.a ≤ t) (θ : ℝ) : 0 < base o t θ :=
  mul_pos (mul_pos (o.rpos ht) (sqrt_pos.mpr (o.φpos ht))) (root_pos ..)

theorem area (o : Orbit) (t θ : ℝ) : U o t θ * V o t θ = o.R t := by
  have := root_pos (o.s t) θ
  unfold U V
  field_simp

theorem light (o : Orbit) (t θ : ℝ) : o.R t * base o t θ = lapse o t θ := by
  unfold base lapse
  ring

theorem root_deriv {x θ : ℝ → ℝ} {p w : ℝ} (hx : HasDerivAt x p t) (hθ : HasDerivAt θ w t) :
    HasDerivAt (fun u => root (x u) (θ u)) (((p*tilt (x t) (θ t) +
      w*spin (x t) (θ t)*sinh (x t))/2)*root (x t) (θ t)) t := by
  have hp := cone_pos (x t) (θ t)
  have he := (dcone hx hθ).sqrt hp.ne'
  have hr := root_pos (x t) (θ t)
  convert! he using 1
  rw [eq_div_iff (by positivity)]
  change _ * (2*root (x t) (θ t)) = _
  have hs : root (x t) (θ t) ^ 2 = cone (x t) (θ t) := root_sq ..
  simp only [tilt,spin]
  field_simp
  linear_combination (p*(sinh (x t) - cos (θ t)*cosh (x t)) +
    w*sin (θ t)*sinh (x t))*hs

theorem droot (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (fun u => root (o.s u) θ)
      (-(pose o t θ).rates.w * root (o.s t) θ) t := by
  convert! root_deriv (o.flow t ht).hs (hasDerivAt_const t θ) using 1
  simp [pose,Polar.rates]
  ring

theorem xroot (o : Orbit) (t θ : ℝ) :
    HasDerivAt (fun u => root (o.s t) (line o t θ u))
      ((pose o t θ).rates.a * root (o.s t) θ) 0 := by
  convert! root_deriv (hasDerivAt_const (0:ℝ) (o.s t)) (dline o t θ) using 1
  simp only [pose,Polar.rates,line,Orbit.j,zero_mul,mul_zero,add_zero,zero_add]
  ring

theorem dlapse (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (fun u => lapse o u θ) (-(tr (pose o t θ).rates)*lapse o t θ) t := by
  convert! (((o.flow t ht).hR.pow 2).mul (twist_deriv ht)).mul (droot ht θ) using 1
  simp [lapse,pose,tr,Polar.rates]
  ring

theorem xlapse (o : Orbit) (t θ : ℝ) :
    HasDerivAt (fun u => lapse o t (line o t θ u)) ((pose o t θ).rates.a*lapse o t θ) 0 := by
  convert! (xroot o t θ).const_mul (o.R t ^2 * √(o.φ t)) using 1
  unfold lapse
  ring

theorem du (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (fun u => U o u θ) ((pose o t θ).rates.w * U o t θ) t := by
  have hp := root_pos (o.s t) θ
  convert! (hasDerivAt_const t (1:ℝ)).div (droot ht θ) hp.ne' using 1
  unfold U
  field_simp
  ring

theorem xu (o : Orbit) (t θ : ℝ) :
    HasDerivAt (fun u => U o t (line o t θ u)) ((pose o t θ).rates.g * U o t θ) 0 := by
  have hp := root_pos (o.s t) θ
  have he : line o t θ 0 = θ := by simp [line]
  convert! (hasDerivAt_const (0:ℝ) (1:ℝ)).div (xroot o t θ) (by rw [he]; exact hp.ne') using 1
  rw [he]
  unfold U
  simp only [Polar.rates,neg_mul]
  field_simp
  ring

theorem dv (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (fun u => V o u θ) (-(o.n t+(pose o t θ).rates.w) * V o t θ) t := by
  convert! (o.flow t ht).hR.mul (droot ht θ) using 1
  unfold V
  ring

theorem xv (o : Orbit) (t θ : ℝ) :
    HasDerivAt (fun u => V o t (line o t θ u)) (-(pose o t θ).rates.g * V o t θ) 0 := by
  convert! (xroot o t θ).const_mul (o.R t) using 1
  simp only [V,Polar.rates]
  ring

theorem db (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (fun u => base o u θ) ((o.n t-tr (pose o t θ).rates) * base o t θ) t := by
  convert! ((o.flow t ht).hR.mul (twist_deriv ht)).mul (droot ht θ) using 1
  simp only [base,Pi.mul_apply,tr,pose,Polar.rates]
  ring

theorem xb (o : Orbit) (t θ : ℝ) :
    HasDerivAt (fun u => base o t (line o t θ u)) ((pose o t θ).rates.a * base o t θ) 0 := by
  convert! (xroot o t θ).const_mul (o.R t * √(o.φ t)) using 1
  unfold base
  ring

theorem dq (ht : o.a ≤ t) (c θ : ℝ) :
    HasDerivAt (fun u => shear o c u θ)
      (2*(pose o t θ).rates.v*V o t θ/U o t θ) t := by
  have hp := root_pos (o.s t) θ
  convert! (((o.dh ht).sub_const (o.h o.a)).const_mul 2 |>.const_add c).sub
    ((o.flow t ht).hp.mul_const (cos θ)) using 1
  simp only [pose,Polar.rates,U,V,Orbit.j,tilt]
  rw [← root_sq]
  field_simp
  ring

theorem xq (o : Orbit) (c t θ : ℝ) :
    HasDerivAt (fun u => shear o c t (line o t θ u))
      (2*(pose o t θ).rates.z*V o t θ/U o t θ) 0 := by
  have hp := root_pos (o.s t) θ
  convert! ((dline o t θ).cos.const_mul (o.p t)).const_sub
    (c+2*(o.h t-o.h o.a)) using 1
  simp only [pose,Polar.rates,U,V,spin,line,mul_zero,add_zero]
  rw [← root_sq]
  field_simp

theorem connection_speed (ht : o.a ≤ t) (θ : ℝ) :
    V o t θ * o.φ t = 2*(pose o t θ).rates.p*base o t θ := by
  simp only [V,pose,Polar.rates,base]
  linear_combination -o.R t * root (o.s t) θ * sq_sqrt (o.φpos ht).le

theorem time_connection (ht : o.a ≤ t) (θ : ℝ) (i j k : Axis) :
    HasDerivAt (fun u => gamma (pose o u θ).rates i j k/lapse o u θ)
      (gamma (pose o t θ).jet.t i j k/lapse o t θ) t :=
  (temporal ht θ).connection (dlapse ht θ) (lapse_pos ht θ) i j k

theorem space_connection (ht : o.a ≤ t) (θ : ℝ) (i j k : Axis) :
    HasDerivAt (fun u => gamma (pose o t (line o t θ u)).rates i j k/lapse o t (line o t θ u))
      (gamma (pose o t θ).jet.b i j k/lapse o t θ) 0 := by
  have h0 : line o t θ 0 = θ := by simp [line]
  have h : HasDerivAt (fun u => lapse o t (line o t θ u))
      ((pose o t θ).rates.a*lapse o t (line o t θ 0)) 0 := by rw [h0]; exact xlapse ..
  have hp : 0 < lapse o t (line o t θ 0) := lapse_pos ht _
  have he := (across o t θ).connection h hp i j k
  rw [h0] at he
  exact he

end
end Tidal.Frame
