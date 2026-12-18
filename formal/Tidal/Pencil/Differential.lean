import Tidal.Pencil.Slope

open Set Filter Topology Real
namespace Tidal.Pencil
noncomputable section
open Tidal.Residue
open scoped Classical

/-! The speciality index and its directional derivative from
the two coefficients of a monic trace-free cubic. -/

section
variable {F : Type} [Field F] [CharZero F]

def rate (I J i j : F) := 27*J*(2*j*I-3*J*i)/(4*I^4)
def pair (v w : F) := v^2+v*w+w^2
def prod (v w : F) := -(v+w)*v*w
def dpair (v w p q : F) := (2*v+w)*p+(v+2*w)*q
def dprod (v w p q : F) := -(2*v+w)*w*p-(v+2*w)*v*q

theorem normalize {v m : F} (hv : v ≠ 0) (he : 1+m*(1+m) ≠ 0) :
    pair v (m*v) ≠ 0 ∧
    index (pair v (m*v)) (prod v (m*v)) = index (1+m*(1+m)) (m*(1+m)) := by
  have hi : pair v (m*v) = v^2*(1+m*(1+m)) := by unfold pair; ring
  have hj : prod v (m*v) = -v^3*(m*(1+m)) := by unfold prod; ring
  rw [hi,hj,index,index]
  refine ⟨mul_ne_zero (by positivity) he,?_⟩
  field_simp

theorem tangent {v m : F} (hv : v ≠ 0) (he : 1+m*(1+m) ≠ 0)
    (hg : 1+m ≠ 0) (p b : F) :
    let w := m*v
    let q := m*p+b*m*v
    rate (pair v w) (prod v w) (dpair v w p q) (dprod v w p q) =
      b*index (1+m*(1+m)) (m*(1+m))*((1+2*m)*(2-m*(1+m))/((1+m)*(1+m*(1+m)))) := by
  dsimp only
  rw [rate,index,show pair v (m*v) = v^2*(1+m*(1+m)) by unfold pair; ring]
  unfold prod dpair dprod
  field_simp
  ring

end

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {m : Z R}

def ii (R : Type) [Field R] : Z R := ⟨0,1⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mul_i (x : R) (w : Z R) : (ii R*cx x*w).im = x*w.re := by
  simp [ii,cx]

theorem tangent_sign {v w p q : Z R} {b : R}
    (hv : v ≠ 0) (he : w = m*v) (hq : q = m*p+ii R*cx b*m*v)
    (hx : 1 < x m) (hz : m.im ≠ 0) (hb : b ≠ 0) :
    let r := rate (pair v w) (prod v w) (dpair v w p q) (dprod v w p q)
    (y m = x m → 0 < b*r.im) ∧ (y m = 1 → b*r.im < 0) := by
  have hg : 1+m ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_right h] at hx
    simp [norm,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] at hx
  subst w q
  dsimp only
  rw [tangent hv (regular hx) hg p (ii R*cx b)]
  change (y m = x m → 0 < b*(ii R*cx b*S m*L m).im) ∧
    (y m = 1 → b*(ii R*cx b*S m*L m).im < 0)
  rw [mul_assoc (ii R*cx b),mul_i,← mul_assoc,← sq]
  constructor
  · intro hy
    rw [hit_value hx hy]
    simp only [cx,QuadraticAlgebra.re_mul,QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im,mul_zero,zero_mul,add_zero]
    exact mul_pos (sq_pos_of_ne_zero hb) (mul_pos_of_neg_of_neg (hit_neg hx) (L_hit hx hy))
  intro hy
  rw [era_value hx hy]
  simp only [cx,QuadraticAlgebra.re_mul,QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im,mul_zero,zero_mul,add_zero]
  have ha := sub_pos.mpr hx
  have hu := zero_lt_one.trans hx
  have hp : 0 < era (x m) := by unfold era; positivity
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb)
    (mul_neg_of_pos_of_neg hp (L_era hx hy hz))

end
end Tidal.Pencil
