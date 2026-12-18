import Tidal.Rigidity.Radial

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical
open Turn Tidal.Frame
open Tides

/-! Only three real coefficients are needed to test
inhomogeneity, all independent of angle. -/

def evenPart {R : Type} [CommRing R] (H n P C J E : R) :=
  4*(H^2+C^2)*E-E^2-4*n*J*(H*J+C*P)

def oddPart {R : Type} [CommRing R] (H n P C J E : R) :=
  -6*((H*E-n*J^2)*P+C*J*E)

theorem polynomial {R : Type} [CommRing R] {H n P C J D : R} (z : R)
    (he : 4*n*(H-n) = P^2+J^2+D^2) :
    let E := P^2+J^2
    quad (⟨n,H,D,P,J,C,z⟩ : Input R) =
      evenPart H n P C J E+oddPart H n P C J E*z+3*E^2*z^2 := by
  simp only [quad,I,pencil,minor,evenPart,oddPart]
  linear_combination -(P^2+J^2)*he

def realPart (a b d h z : ℝ) :=
  a*(h^2-z^2)+b*h*(h^2-3*z^2)+d*(h^4-6*h^2*z^2+z^4)
def slopePart (a b d h z : ℝ) :=
  2*a*h+b*(3*h^2-z^2)+4*d*h*(h^2-z^2)

theorem parts (a b d h z : ℝ) :
    let w : ℂ := ⟨h,z⟩
    w^2*((a:ℂ)+b*w+d*w^2) =
      ⟨realPart a b d h z,z*slopePart a b d h z⟩ := by
  apply Complex.ext <;> simp [sq,realPart,slopePart] <;> ring

variable {o : Orbit} {t : ℝ}

def wall (o : Orbit) (t : ℝ) := o.R t*cosh (o.s t)

def a₀ (o : Orbit) (t : ℝ) :=
  evenPart (o.h t) (o.n t) (o.p t) (wall o t) (o.j t) (o.e t)
def a₁ (o : Orbit) (t : ℝ) :=
  oddPart (o.h t) (o.n t) (o.p t) (wall o t) (o.j t) (o.e t)
def a₂ (o : Orbit) (t : ℝ) := 3*o.e t^2

def coeff (o : Orbit) (x : Base) :=
  (o.R x.1)⁻¹^8 * (o.φ x.1)⁻¹^2 * (cone (o.s x.1) x.2)⁻¹^2 / 8

theorem coeff_eq {x : Base} (hx : o.a ≤ x.1) :
    coeff o x = (lapse o x.1 x.2 ^ 4)⁻¹/8 := by
  simp only [lapse,coeff,mul_pow,show (4:ℕ) = 2*2 by rfl,
    pow_mul,sq_sqrt (o.φpos hx).le,root_sq]
  ring
def h (o : Orbit) (x : Base) := tilt (o.s x.1) x.2
def z (o : Orbit) (x : Base) := spin (o.s x.1) x.2

def even (o : Orbit) (x : Base) :=
  coeff o x*realPart (a₀ o x.1) (a₁ o x.1) (a₂ o x.1) (h o x) (z o x)
def odd (o : Orbit) (x : Base) :=
  coeff o x*(z o x*slopePart (a₀ o x.1) (a₁ o x.1) (a₂ o x.1) (h o x) (z o x))

def scalar (o : Orbit) (x : Base) :=
  Matrix.trace (physical (pose o x.1 x.2) (lapse o x.1 x.2)^2)

theorem trace_quad (ht : o.a ≤ t) (θ : ℝ) :
    quad (data (pose o t θ)) =
      (a₀ o t:ℂ)+(a₁ o t:ℂ)*phase (pose o t θ)+(a₂ o t:ℂ)*phase (pose o t θ)^2 := by
  let r := pose o t θ
  have hr : 4*(r.n:ℂ)*(r.H-r.n) = (r.P:ℂ)^2+r.J^2+(r.D:ℂ)^2 := by
    exact_mod_cast (pose_valid ht θ).2.1
  refine (polynomial (phase r) (C := (r.C:ℂ)) hr).trans ?_
  simp only [a₀,a₁,a₂,Orbit.e,evenPart,oddPart]
  push_cast
  rfl

theorem scalar_eq {x : Base} (hx : o.a ≤ x.1) :
    scalar o x = ⟨even o x,odd o x⟩ := by
  rw [scalar,physical_eq (pose_valid hx _),smul_pow,Matrix.trace_smul,smul_eq_mul,A,
    (invariants _ (trace _)).1]
  have he := trace_quad hx x.2
  have hq : phase (pose o x.1 x.2)^2*quad (data (pose o x.1 x.2)) =
      (⟨realPart (a₀ o x.1) (a₁ o x.1) (a₂ o x.1) (h o x) (z o x),
        z o x*slopePart (a₀ o x.1) (a₁ o x.1) (a₂ o x.1) (h o x) (z o x)⟩ : ℂ) := by
    rw [he]
    exact parts ..
  calc
    _ = (coeff o x:ℂ)*(phase (pose o x.1 x.2)^2*quad (data (pose o x.1 x.2))) := by
      rw [coeff_eq hx]
      unfold quad
      push_cast
      ring
    _ = _ := by rw [hq]; apply Complex.ext <;> simp [even,odd]

end
end Tidal.Rigidity
