import Tidal.Particle.Shell

open Set Filter Topology Real
namespace Tidal.Particle
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Transport of metric coefficients along an arbitrary angular
path with instantaneous velocity R v. -/

open Sky
variable {o : Orbit} {t v : ℝ} {θ : ℝ → ℝ}

theorem d_root (ht : o.a ≤ t) (hx : HasDerivAt θ (o.R t*v) t) :
    let r := (pose o t (θ t)).rates
    HasDerivAt (fun s => root (o.s s) (θ s))
      ((-r.w+r.a*v)*root (o.s t) (θ t)) t := by
  convert! root_deriv (o.flow _ ht).hs hx using 1
  simp only [pose,Polar.rates,Orbit.j]
  ring

theorem d_U (ht : o.a ≤ t) (hx : HasDerivAt θ (o.R t*v) t) :
    let r := (pose o t (θ t)).rates
    HasDerivAt (fun s => U o s (θ s)) ((r.w+r.g*v)*U o t (θ t)) t := by
  have hh := d_root ht hx
  have hr := root_pos (o.s t) (θ t)
  convert! (hasDerivAt_const t (1:ℝ)).div hh hr.ne' using 1
  simp only [U,Polar.rates]
  field_simp
  ring

theorem d_V (ht : o.a ≤ t) (hx : HasDerivAt θ (o.R t*v) t) :
    let r := (pose o t (θ t)).rates
    HasDerivAt (fun s => V o s (θ s)) (-(r.n+r.w+r.g*v)*V o t (θ t)) t := by
  convert! (o.flow _ ht).hR.mul (d_root ht hx) using 1
  simp only [V,Polar.rates,pose]
  ring

theorem d_base (ht : o.a ≤ t) (hx : HasDerivAt θ (o.R t*v) t) :
    let r := (pose o t (θ t)).rates
    HasDerivAt (fun s => base o s (θ s)) ((r.n-tr r+r.a*v)*base o t (θ t)) t := by
  convert! ((o.flow _ ht).hR.mul (twist_deriv ht)).mul (d_root ht hx) using 1
  simp only [base,Polar.rates,pose,tr,Pi.mul_apply]
  ring

theorem d_lapse (ht : o.a ≤ t) (hx : HasDerivAt θ (o.R t*v) t) :
    let r := (pose o t (θ t)).rates
    HasDerivAt (fun s => lapse o s (θ s)) ((-tr r+r.a*v)*lapse o t (θ t)) t := by
  simp_rw [← light]
  convert! (o.flow _ ht).hR.mul (d_base ht hx) using 1
  simp only [pose,Polar.rates]
  ring

theorem d_Q (ht : o.a ≤ t) (hx : HasDerivAt θ (o.R t*v) t) (a : Mark) :
    let r := (pose o t (θ t)).rates
    HasDerivAt (fun s => (back o s).Q a (θ s))
      (2*(r.v+r.z*v)*V o t (θ t)/U o t (θ t)) t := by
  have hr := root_pos (o.s t) (θ t)
  convert! (((o.dh ht).const_mul 2).const_add a.c).sub ((o.flow _ ht).hp.mul hx.cos) using 1
  simp only [pose,Polar.rates,Orbit.j,tilt,spin,V,U]
  rw [← root_sq]
  field_simp
  ring

theorem ratio {a b : ℝ → ℝ} {r q : ℝ} (ha : HasDerivAt a r t)
    (hb : HasDerivAt b (q*b t) t) (h : 0 < b t) :
    HasDerivAt (fun u => a u/b u) (r/b t-q*(a t/b t)) t := by
  convert! ha.div hb h.ne' using 1
  field_simp

open Axis

def acceleration (r : Rates) (u : Velocity) (i : Axis) :=
  -contract fun j => contract fun k => gamma r j k i * u.atAxis j * u.atAxis k

theorem accel_x (r : Rates) (u : Velocity) :
    acceleration r u X = -(u.G*r.w+u.b*r.g)*u.x := by
  simp [acceleration,contract,Velocity.atAxis,gamma]
  ring

theorem accel_y (r : Rates) (u : Velocity) :
    acceleration r u Y = (u.G*(r.n+r.w)+u.b*r.g)*u.y-2*(u.G*r.v+u.b*r.z)*u.x := by
  simp [acceleration,contract,Velocity.atAxis,gamma]
  ring

theorem accel_b (r : Rates) (u : Velocity) :
    acceleration r u B = u.b*u.G*(tr r-r.n)-u.G^2*r.a-2*u.G*u.y*r.p+
      (u.x^2-u.y^2)*r.g+2*u.x*u.y*r.z := by
  simp [acceleration,contract,Velocity.atAxis,gamma]
  ring

theorem accel_orthogonal (r : Rates) (u : Velocity) :
    acceleration r u O*u.G = acceleration r u X*u.x + acceleration r u Y*u.y +
      acceleration r u B*u.b := by
  rw [accel_x,accel_y,accel_b]
  simp [acceleration,contract,Velocity.atAxis,gamma]
  ring

namespace Flight

variable {p : ℝ → Plane} {a : Mark} (h : Flight o a p)
include h

theorem boost (ht : 0 ≤ t) : (velocity o a p t).unit :=
  unit (h.zero.le.trans ht) a _ _

theorem dx (ht : 0 ≤ t) :
    let r := (pose o t (p t 0)).rates
    let u := velocity o a p t
    HasDerivAt (fun s => (velocity o a p s).x) (acceleration r u X/u.G) t := by
  have hs := h.zero.le.trans ht
  have he := ratio (hasDerivAt_const t a.m) (d_U hs (h.tangent ht)) (U_pos ..)
  have hp := (h.boost ht).1
  dsimp only
  rw [accel_x]
  convert! he using 1
  simp only [zero_div,show (velocity o a p t).x = a.m/U o t (p t 0) from rfl]
  field_simp
  ring

theorem dy (ht : 0 ≤ t) :
    let r := (pose o t (p t 0)).rates
    let u := velocity o a p t
    HasDerivAt (fun s => (velocity o a p s).y) (acceleration r u Y/u.G) t := by
  have hs := h.zero.le.trans ht
  have hl := ((d_Q hs (h.tangent ht) a).mul_const a.m).const_sub a.k
  have he := ratio hl (d_V hs (h.tangent ht)) (V_pos hs _)
  have hp := (h.boost ht).1
  have hv := V_pos hs (p t 0)
  have hu := U_pos o t (p t 0)
  dsimp only
  rw [accel_y]
  convert! he using 1
  rw [show (velocity o a p t).x = a.m/U o t (p t 0) from rfl,
    show (velocity o a p t).y = (a.k-(back o t).Q a (p t 0)*a.m)/V o t (p t 0) from rfl]
  field_simp
  ring

theorem db (ht : 0 ≤ t) :
    let r := (pose o t (p t 0)).rates
    let u := velocity o a p t
    HasDerivAt (fun s => (velocity o a p s).b) (acceleration r u B/u.G) t := by
  have hs := h.zero.le.trans ht
  have he := ratio (h.momentum ht) (d_base hs (h.tangent ht)) (base_pos hs _)
  let u := velocity o a p t
  let r := (pose o t (p t 0)).rates
  have hg : r.g = -r.a := by simp [r,Polar.rates]; ring
  have hp := h.boost ht
  have hu : 0 < u.G := hp.1
  have hb : u.G^2 = 1+u.x^2+u.y^2+u.b^2 := hp.2
  have hd : o.R t*u.G*(back o t).force a (p t 0) (p t 1)/base o t (p t 0) =
      -r.a*(1+2*u.x^2)+2*r.z*u.x*u.y := pressure hs a (p t 0) (p t 1)
  have hk := twisted hs a (p t 0) (p t 1)
  dsimp only
  rw [accel_b]
  convert! he using 1
  rw [sub_div,hk]
  apply (div_eq_iff hu.ne').mpr
  conv_rhs => rw [sub_mul,sub_mul,div_mul_eq_mul_div,mul_right_comm (o.R t),hd]
  change u.b*u.G*(tr r-r.n)-u.G^2*r.a-2*u.G*u.y*r.p+(u.x^2-u.y^2)*r.g+2*u.x*u.y*r.z =
    -r.a*(1+2*u.x^2)+2*r.z*u.x*u.y-2*r.p*u.y*u.G-(r.n-tr r+r.a*(u.b/u.G))*u.b*u.G
  rw [hg]
  field_simp
  linarith only [congrArg (fun z => z*r.a) hb]

theorem dG (ht : 0 ≤ t) :
    let r := (pose o t (p t 0)).rates
    let u := velocity o a p t
    HasDerivAt (fun s => (velocity o a p s).G) (acceleration r u O/u.G) t := by
  let V := velocity o a p
  let r := (pose o t (p t 0)).rates
  have hh : 0 < (V t).G := (h.boost ht).1
  have he : (V t).G^2 = 1+(V t).x^2+(V t).y^2+(V t).b^2 := (h.boost ht).2
  have hd : HasDerivAt (fun s => 1+(V s).x^2+(V s).y^2+(V s).b^2)
      (2*acceleration r (V t) O) t := by
    convert! ((((h.dx ht).pow 2).const_add 1).add ((h.dy ht).pow 2)).add ((h.db ht).pow 2)
      using 1
    change 2*acceleration r (V t) O = 2*(V t).x^(2-1)* (acceleration r (V t) X/(V t).G) +
      2*(V t).y^(2-1)*(acceleration r (V t) Y/(V t).G) + 2*(V t).b^(2-1)*(acceleration r (V t) B/(V t).G)
    field_simp
    norm_num
    linarith only [accel_orthogonal r (V t)]
  have h1 := hd.sqrt (he ▸ (sq_pos_of_pos hh).ne')
  rw [← he,sqrt_sq hh.le,show 2*acceleration r (V t) O/(2*(V t).G) = acceleration r (V t) O/(V t).G
    by field_simp] at h1
  apply h1.congr_of_eventuallyEq
  have hu := o.flow _ (h.zero.le.trans ht)
  filter_upwards [hu.hR.continuousAt.eventually (lt_mem_nhds hu.area),
    hu.hφ.continuousAt.eventually (lt_mem_nhds hu.twist)] with s hs hp
  have hk : (V s).unit := unit_of (o := o) hs hp a _ _
  rw [← hk.2,sqrt_sq hk.1.le]

theorem geodesic (ht : 0 ≤ t) (i : Axis) :
    HasDerivAt (fun s => (velocity o a p s).atAxis i)
      (acceleration (pose o t (p t 0)).rates (velocity o a p t) i/(velocity o a p t).G) t := by
  cases i with
  | O => exact h.dG ht
  | X => exact h.dx ht
  | Y => exact h.dy ht
  | B => exact h.db ht

end Flight

end
end Tidal.Particle
