import Tidal.Residue.Algebra

open Set Filter Topology Real
namespace Tidal.Pencil
noncomputable section
open Tidal.Residue
open scoped Classical

/-! Exact triangle identities over any ordered field. Write x and y
for the squared lengths of the third and first sides with the second
side normalized. We retain the full factorization, including signs. -/

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def index {F : Type} [Field F] (I J : F) := 27*J^2/(4*I^3)
def S (m : Z R) := index (1+m*(1+m)) (m*(1+m))
def x (m : Z R) := ns m
def y (m : Z R) := ns (1+m)
def d (m : Z R) := ns (1+m*(1+m))
def hit (u : R) := -(27*u^2)/(4*(u-1)^3)
def era (u : R) := 27*u/(4*(u-1)^3)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem norm (m : Z R) : x m = m.re^2+m.im^2 := ns_eq m

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem side (m : Z R) : y m = 1+x m+2*m.re := by
  rw [y,ns_eq,norm]
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_one,QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_one]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem denom (m : Z R) :
    2*d m = (x m-y m)^2+(x m-1)^2+(y m-1)^2 := by
  rw [d,ns_eq,side,norm]
  simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  ring

variable {m : Z R}

theorem den (h : 1 < x m) : 0 < d m := by
  linarith only [denom m,sq_pos_of_pos (sub_pos.mpr h),sq_nonneg (x m-y m),sq_nonneg (y m-1)]

theorem regular (h : 1 < x m) : 1+m*(1+m) ≠ 0 := ns_pos.mp (den h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem quad (m : Z R) :
    m*(1+m) = (cx (y m)-cx (x m))*m-cx (x m) := by
  rw [side,norm]
  ext <;> simp only [cx,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring

theorem coeff (w : Z R) :
    (index (1+w) w).im = (27/4)*(w.im*(2*w.re+3*ns w-ns w^2))/ns (1+w)^3 := by
  rw [index,show 27*w^2/(4*(1+w)^3) = cx (27/4)*(w^2/(1+w)^3) by
    rw [map_div₀,map_ofNat,map_ofNat,div_mul_eq_div_div]; ring]
  simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im,zero_mul,add_zero,cx]
  rw [im_div,map_pow]
  simp only [ns_eq,pow_succ,pow_zero,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_add,QuadraticAlgebra.re_add,QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]
  ring

theorem factor (m : Z R) :
    (S m).im = (27/4)*m.im*(x m-y m)*(x m-1)*(y m-1)*(x m*y m+x m+y m)/(d m)^3 := by
  have h1 : (m*(1+m)).im = m.im*(y m-x m) := by
    rw [side]; simp [QuadraticAlgebra.im_one,QuadraticAlgebra.re_one]; ring
  have h2 : 2*(m*(1+m)).re = (y m-x m)^2-x m-y m := by
    rw [side,norm]; simp [QuadraticAlgebra.im_one,QuadraticAlgebra.re_one]; ring
  rw [S,coeff,h1,h2,map_mul]
  change 27/4*(m.im*(y m-x m)*((y m-x m)^2-x m-y m+3*(x m*y m)-(x m*y m)^2))/(d m)^3 = _
  ring

theorem hit_value (hx : 1 < x m) (hy : y m = x m) : S m = cx (hit (x m)) := by
  rw [S,index,quad,hy,sub_self,zero_mul,zero_sub,hit,map_div₀,map_neg,map_mul,map_pow,map_mul,
    map_pow,map_sub,map_one,map_ofNat,map_ofNat]
  have hn : cx (x m)-1 ≠ 0 := by
    rw [← map_one cx,← map_sub]
    exact (map_ne_zero _).mpr (sub_pos.mpr hx).ne'
  rw [show 1 + -cx (x m) = -(cx (x m)-1) by ring]
  field_simp

theorem era_value (hx : 1 < x m) (hy : y m = 1) : S m = cx (era (x m)) := by
  have he : (1+m) ≠ 0 := ns_pos.mp (show 0 < y m by rw [hy]; exact one_pos)
  have hh := quad m
  rw [hy,map_one] at hh
  have hd : 1+m*(1+m) = -(cx (x m)-1)*(1+m) := by rw [hh]; ring
  have hp : m^2 = -cx (x m)*(1+m) := by linear_combination hh
  rw [S,index,hd,mul_pow m,hp,mul_pow (-(cx _-1)),era,map_div₀,map_mul,map_mul,map_pow,
    map_sub,map_one,map_ofNat,map_ofNat]
  have hn : cx (x m)-1 ≠ 0 := by
    rw [← map_one cx,← map_sub]
    exact (map_ne_zero _).mpr (sub_pos.mpr hx).ne'
  field_simp

theorem real (hx : 1 < x m) (hz : m.im ≠ 0) :
    (S m).im = 0 ↔ y m = x m ∨ y m = 1 := by
  have hp := zero_lt_one.trans hx
  have hy : 0 ≤ y m := ns_nonneg _
  have hr : 0 < x m*y m+x m+y m := by positivity
  rw [factor,div_eq_zero_iff]
  norm_num [hz,hr.ne',(den hx).ne',sub_eq_zero,hx.ne']
  exact or_congr eq_comm Iff.rfl

end
end Tidal.Pencil
