import Tidal.Frame.Metric

open Set Filter Topology Real
namespace Tidal.Frame
noncomputable section
open Turn
open scoped Classical

/-! The two connection potentials and the orthonormal coframe
in coordinates (lambda, xi^1, xi^2, theta). -/

open Axis

def primitive (a : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ u in a..t, f (max a u)

theorem primitive_deriv {a t : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ici a)) (ht : a ≤ t) :
    HasDerivAt (primitive a f) (f t) t := by
  have h : Continuous (fun u => f (max a u)) :=
    hf.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left a x)
  unfold primitive
  simpa only [max_eq_right ht] using (intervalIntegral.integral_hasDerivAt_right (a := a)
    (b := t) (h.intervalIntegrable _ _) h.aestronglyMeasurable.stronglyMeasurableAtFilter
    h.continuousAt)

def meanA (o : Orbit) (c : ℝ) :=
  primitive o.a (fun t => -(c+2*(o.h t-o.h o.a))*o.φ t)
def waveA (o : Orbit) := primitive o.a (fun t => o.p t*o.φ t)
def A₁ (o : Orbit) (c t θ : ℝ) := meanA o c t + waveA o t*cos θ
def A₂ (o : Orbit) (t : ℝ) := 2*(o.n o.a-o.n t)

variable {o : Orbit} {t : ℝ}

theorem dA₁ (ht : o.a ≤ t) (c θ : ℝ) :
    HasDerivAt (fun u => A₁ o c u θ) (-(shear o c t θ)*o.φ t) t := by
  have hh : ContinuousOn o.h (Ici o.a) := fun _ h => (o.dh h).continuousAt.continuousWithinAt
  have hp : ContinuousOn o.p (Ici o.a) := fun _ h => (o.flow _ h).hp.continuousAt.continuousWithinAt
  have hd : ContinuousOn o.φ (Ici o.a) := fun _ h => (o.flow _ h).hφ.continuousAt.continuousWithinAt
  have hf : HasDerivAt (meanA o c) (-(c+2*(o.h t-o.h o.a))*o.φ t) t :=
    primitive_deriv ((continuousOn_const.add
      (continuousOn_const.mul (hh.sub continuousOn_const))).neg.mul hd) ht
  have he : HasDerivAt (waveA o) (o.p t*o.φ t) t := primitive_deriv (hp.mul hd) ht
  convert! hf.add (he.mul_const (cos θ)) using 1
  unfold shear
  ring

theorem dA₂ (ht : o.a ≤ t) : HasDerivAt (A₂ o) (o.φ t) t := by
  convert! (((o.flow t ht).hn.const_sub (o.n o.a)).const_mul 2) using 1
  ring

theorem connection_zero (o : Orbit) (c θ : ℝ) : A₁ o c o.a θ = 0 ∧ A₂ o o.a = 0 := by
  simp [A₁,A₂,waveA,meanA,primitive]

structure Vector where
  o : ℝ
  x : ℝ
  y : ℝ
  b : ℝ

def values (r : Orbit) (c t θ : ℝ) (d : Vector) : Axis → ℝ
  | O => lapse r t θ * d.o
  | X => U r t θ * (d.x + A₁ r c t θ*d.b + shear r c t θ*(d.y + A₂ r t*d.b))
  | Y => V r t θ * (d.y + A₂ r t*d.b)
  | B => base r t θ * d.b

def inner (u v : Axis → ℝ) := -u O*v O + u X*v X + u Y*v Y + u B*v B
def metricAt (r : Orbit) (c t θ : ℝ) (d f : Vector) :=
  inner (values r c t θ d) (values r c t θ f)

def dual (r : Orbit) (c t θ : ℝ) : Axis → Vector
  | O => ⟨1/lapse r t θ,0,0,0⟩
  | X => ⟨0,1/U r t θ,0,0⟩
  | Y => ⟨0,-shear r c t θ/V r t θ,1/V r t θ,0⟩
  | B => ⟨0,-A₁ r c t θ/base r t θ,-A₂ r t/base r t θ,1/base r t θ⟩

theorem coframe (ht : o.a ≤ t) (c θ : ℝ) (i j : Axis) :
    values o c t θ (dual o c t θ i) j = if i = j then 1 else 0 := by
  have hl := lapse_pos ht θ
  have hu := U_pos o t θ
  have hv := V_pos ht θ
  have hb := base_pos ht θ
  cases i <;> cases j <;> simp [values,dual,hu.ne',hv.ne'] <;> field_simp <;> ring

theorem orthonormal (ht : o.a ≤ t) (c θ : ℝ) (i j : Axis) :
    metricAt o c t θ (dual o c t θ i) (dual o c t θ j) = if i = j then sign i else 0 := by
  cases i <;> cases j <;> simp [metricAt,inner,coframe ht,sign]

def timeRow (u : Rates) (d : Axis → ℝ) : Axis → ℝ
  | O => -tr u*d O
  | X => u.w*d X + 2*u.v*d Y
  | Y => -(u.n+u.w)*d Y + 2*u.p*d B
  | B => (u.n-tr u)*d B

def spaceRow (u : Rates) (f : ℝ) (d : Axis → ℝ) : Axis → ℝ
  | O => u.a*d O
  | X => u.g*d X + 2*u.z*d Y + f*d B
  | Y => -u.g*d Y
  | B => u.a*d B

theorem time_row (ht : o.a ≤ t) (c θ : ℝ) (d : Vector) (i : Axis) :
    HasDerivAt (fun s => values o c s θ d i)
      (timeRow (pose o t θ).rates (values o c t θ d) i) t := by
  have h := ((dA₂ ht).mul_const d.b).const_add d.y
  cases i with
  | O => simpa only [timeRow,values,mul_assoc] using! (dlapse ht θ).mul_const d.o
  | B => simpa only [timeRow,values,mul_assoc] using! (db ht θ).mul_const d.b
  | Y =>
    convert! (dv ht θ).mul h using 1
    simp only [values,timeRow]
    rw [← mul_assoc (2*_ : ℝ) _ d.b,← connection_speed ht]
    simp only [pose,Polar.rates]
    ring
  | X =>
    have hu := U_pos o t θ
    convert! (du ht θ).mul ((((dA₁ ht c θ).mul_const d.b).const_add d.x).add
      ((dq ht c θ).mul h)) using 1
    simp only [values,timeRow,Pi.add_apply,Pi.mul_apply]
    field_simp
    ring

def shift (o : Orbit) (t θ : ℝ) := -waveA o t * sin θ * o.R t * U o t θ / base o t θ

theorem space_row (ht : o.a ≤ t) (c θ : ℝ) (d : Vector) (i : Axis) :
    HasDerivAt (fun s => values o c t (line o t θ s) d i)
      (spaceRow (pose o t θ).rates (shift o t θ) (values o c t θ d) i) 0 := by
  cases i with
  | O => simpa only [spaceRow,values,mul_assoc] using! (xlapse o t θ).mul_const d.o
  | B => simpa only [spaceRow,values,mul_assoc] using! (xb o t θ).mul_const d.b
  | Y => simpa only [spaceRow,values,mul_assoc] using! (xv o t θ).mul_const (d.y+A₂ o t*d.b)
  | X =>
    have hu := U_pos o t θ
    have hb := base_pos ht θ
    have hf := (((dline o t θ).cos.const_mul (waveA o t)).const_add (meanA o c t))
    convert! (xu o t θ).mul (((hf.mul_const d.b).const_add d.x).add
      ((xq o c t θ).mul_const (d.y + A₂ o t*d.b))) using 1
    simp only [values,spaceRow,Pi.add_apply,A₁,shift,show line o t θ 0 = θ by simp [line]]
    field_simp
    ring

def row (r : Orbit) (c t θ : ℝ) (i : Axis) (v : Vector) (k : Axis) : ℝ := match i with
  | O => deriv (fun s => values r c s θ v k) t
  | B => deriv (fun s => values r c t (line r t θ s) v k) 0
  | _ => 0

def change (u : Rates) (f : ℝ) (i : Axis) (v : Axis → ℝ) (k : Axis) : ℝ := match i with
  | O => timeRow u v k
  | B => spaceRow u f v k
  | _ => 0

theorem row_eq (ht : o.a ≤ t) (c θ : ℝ) (i j k : Axis) :
    row o c t θ i (dual o c t θ j) k =
      change (pose o t θ).rates (shift o t θ) i (fun a => if j = a then 1 else 0) k := by
  rw [← funext (coframe ht c θ j)]
  cases i with
  | O => exact (time_row ht c θ _ k).deriv
  | B => exact (space_row ht c θ _ k).deriv
  | _ => rfl

def comm (r : Orbit) (c t θ : ℝ) (i j k : Axis) :=
  row r c t θ j (dual r c t θ i) k - row r c t θ i (dual r c t θ j) k

theorem coordinate_bracket (ht : o.a ≤ t) (c θ : ℝ) (i j k : Axis) :
    comm o c t θ i j k = bracket (pose o t θ).rates i j k := by
  rw [comm,row_eq ht,row_eq ht]
  cases i <;> cases j <;> cases k <;> simp [change,timeRow,spaceRow,bracket]

theorem coordinate_connection (ht : o.a ≤ t) (c θ : ℝ) (i j k : Axis) :
    2*sign k*gamma (pose o t θ).rates i j k =
    sign k*comm o c t θ i j k - sign i*comm o c t θ j k i + sign j*comm o c t θ k i j := by
  simp only [coordinate_bracket ht,koszul]

def connectionDerivative (r : Orbit) (t θ : ℝ) (i j k l : Axis) : ℝ := match i with
  | O => lapse r t θ*deriv (fun u => gamma (pose r u θ).rates j k l/lapse r u θ) t
  | B => lapse r t θ*deriv (fun u => gamma (pose r t (line r t θ u)).rates j k l /
      lapse r t (line r t θ u)) 0
  | _ => 0

theorem derivative_eq (ht : o.a ≤ t) (θ : ℝ) (i j k l : Axis) :
    connectionDerivative o t θ i j k l = derivative (pose o t θ).jet i j k l := by
  have hp := (lapse_pos ht θ).ne'
  cases i <;> simp only [connectionDerivative,derivative,(time_connection ht θ j k l).deriv,
    (space_connection ht θ j k l).deriv,mul_div_cancel₀ _ hp]

def riemann (r : Orbit) (c t θ : ℝ) (i j k l : Axis) :=
  let g := gamma (pose r t θ).rates
  connectionDerivative r t θ i j k l - connectionDerivative r t θ j i k l +
  contract fun m => g j k m * g i m l - g i k m * g j m l - comm r c t θ i j m * g m k l

theorem riemann_eq (ht : o.a ≤ t) (c θ : ℝ) (i j k l : Axis) :
    riemann o c t θ i j k l = curvature (pose o t θ).jet i j k l := by
  simp only [riemann,coordinate_bracket ht,derivative_eq ht]
  rfl

theorem coordinate_vacuum (ht : o.a ≤ t) (c θ : ℝ) (i j : Axis) :
    (contract fun m => riemann o c t θ m i j m) = 0 := by
  simp only [riemann_eq ht]
  exact Polar.vacuum (pose_valid ht θ) i j

theorem coordinate_weyl (ht : o.a ≤ t) (c θ : ℝ) (i j : Fin 3) :
    (⟨riemann o c t θ (space i) O O (space j),
      -riemann o c t θ (plus i) (minus i) O (space j)⟩ : ℂ) =
    (W (pose o t θ).rates (pose o t θ).jet.b).entry i j := by
  simp only [riemann_eq ht]
  exact Polar.tides (pose_valid ht θ) i j

end
end Tidal.Frame
