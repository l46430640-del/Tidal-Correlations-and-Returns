import Tidal.March.Criterion
import Tidal.Weaver.Directions

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! Logarithmic area time, with state (log a, log d, w±y, u±z).
Here a is the angular null speed and 2d is the squared twist rate.
The two logarithms make the vector field smooth on the full space. -/

abbrev State := Fin 6 → ℝ
abbrev Sheet := Point → State
abbrev Row := ℝ → State

def pack (l b w y u z : ℝ) : State := ![l,b,w+y,w-y,u+z,u-z]

def speeds (v : State) : State :=
  let a := exp (v 0)
  ![0,0,-a,a,-a,a]

def force (v : State) : State :=
  let d := exp (v 1)
  let w := (v 2 + v 3)/2
  let y := (v 2 - v 3)/2
  let u := (v 4 + v 5)/2
  let z := (v 4 - v 5)/2
  pack (d-1) (2+d-(w^2+y^2+u^2+z^2)/2)
    (d*w+u^2-z^2) ((d-1)*y) (d*u-(1+w)*u+y*z) (d*z+w*z-y*u)

def equations : March.Law (Fin 6) where
  V := speeds
  F := force
  velocity := contDiff_pi.mpr fun i => by fin_cases i <;> simp [speeds] <;> fun_prop
  force := contDiff_pi.mpr fun i => by fin_cases i <;> simp [force,pack] <;> fun_prop

abbrev Slab (f : Row) (U : Set ℝ) (v : Sheet) := March.Run equations 1 0 f U v

def l (v : Sheet) (p : Point) := v p 0
def b (v : Sheet) (p : Point) := v p 1
def a (v : Sheet) (p : Point) := exp (l v p)
def d (v : Sheet) (p : Point) := exp (b v p)
def w (v : Sheet) (p : Point) := (v p 2 + v p 3)/2
def y (v : Sheet) (p : Point) := (v p 2 - v p 3)/2
def u (v : Sheet) (p : Point) := (v p 4 + v p 5)/2
def z (v : Sheet) (p : Point) := (v p 4 - v p 5)/2
def E (v : Sheet) (p : Point) := w v p^2 + y v p^2 + u v p^2 + z v p^2
def J (v : Sheet) (p : Point) := w v p*y v p + u v p*z v p
def cross (v : Sheet) (p : Point) := w v p^2 - y v p^2 - u v p^2 + z v p^2

def constraint (v : Sheet) (p : Point) := a v p*ang (b v) p+J v p

theorem a_pos (v : Sheet) (p : Point) : 0 < a v p := exp_pos _
theorem d_pos (v : Sheet) (p : Point) : 0 < d v p := exp_pos _
theorem E_nonneg (v : Sheet) (p : Point) : 0 ≤ E v p := by unfold E; positivity

theorem cross_le (v : Sheet) (p : Point) : |cross v p| ≤ E v p := by
  unfold cross E
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (w v p),sq_nonneg (u v p),
    sq_nonneg (y v p),sq_nonneg (z v p)]

theorem J_le (v : Sheet) (p : Point) : 2*|J v p| ≤ E v p := by
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul,abs_le]
  unfold J E
  constructor <;> linarith [sq_nonneg (w v p - y v p),sq_nonneg (u v p - z v p),
    sq_nonneg (w v p + y v p),sq_nonneg (u v p + z v p)]

variable {f : Row} {U : Set ℝ} {v : Point → Fin 6 → ℝ} {p : Point} {t x R : ℝ}

abbrev T := ((1,0):Point)
abbrev X := ((0,1):Point)

theorem value {g : Scalar} {q : Point} (h : ContDiffAt ℝ ∞ g p) :
    Along p q g (diff q g p) :=
  along (h.differentiableAt (by simp)) (line_diff ..) (line_zero ..)

theorem at_time {g : Scalar} {r : ℝ} (h : ContDiffAt ℝ ∞ g p) (ht : Along p T g r) :
    HasDerivAt (fun s => g (s,p.2)) r p.1 :=
  (radial (R := p.1) (x := p.2) (h.differentiableAt (by simp))).congr_deriv ((value h).unique ht)

theorem at_angle {g : Scalar} {r : ℝ} (h : ContDiffAt ℝ ∞ g p) (ht : Along p X g r) :
    HasDerivAt (fun s => g (p.1,s)) r p.2 :=
  (angular (R := p.1) (x := p.2) (h.differentiableAt (by simp))).congr_deriv ((value h).unique ht)

theorem comp_coord {ι : Type} [Fintype ι] {g : Point → ι → ℝ} {p : Point}
    (h : DifferentiableAt ℝ g p) (q : Point) (i : ι) :
    Along p q (fun s => g s i) (fderiv ℝ g p q i) := by
  have hm : DifferentiableAt ℝ g (line p q 0) := by rwa [line_zero]
  have hh := hm.hasFDerivAt.comp_hasDerivAt 0 (line_diff p q)
  rw [line_zero] at hh
  exact hasDerivAt_pi.mp hh i

namespace Slab
variable (h : Slab f U v) (hp : p.1 ∈ U)
include h hp

theorem coord (q : Point) (i : Fin 6) :
    Along p q (fun s => v s i) (fderiv ℝ v p q i) :=
  comp_coord (h.toSolves.d hp) q i
theorem coordT (i : Fin 6) :
    Along p T (fun s => v s i) (equations.F (v p) i - equations.V (v p) i*March.dx v p i) :=
  (h.coord hp T i).eq (congrFun (h.flow hp) i)

theorem Tl : Along p T (l v) (d v p-1) :=
  (h.coordT hp 0).eq (by simp [equations,force,pack,speeds,d,b])

theorem Tb : Along p T (b v) (2+d v p-E v p/2) :=
  (h.coordT hp 1).eq (by simp [equations,force,pack,speeds,d,b,E,w,y,u,z])

theorem sm_l : ContDiffAt ℝ ∞ (l v) p := by
  have := h.smooth hp
  unfold l
  fun_prop

theorem sm_b : ContDiffAt ℝ ∞ (b v) p := by
  have := h.smooth hp
  unfold b
  fun_prop

theorem sm_a : ContDiffAt ℝ ∞ (a v) p := by
  have := h.smooth hp
  unfold a l
  fun_prop

theorem sm_d : ContDiffAt ℝ ∞ (d v) p := by
  have := h.smooth hp
  unfold d b
  fun_prop

theorem sm_w : ContDiffAt ℝ ∞ (w v) p := by
  have := h.smooth hp
  unfold w
  fun_prop

theorem sm_y : ContDiffAt ℝ ∞ (y v) p := by
  have := h.smooth hp
  unfold y
  fun_prop

theorem sm_u : ContDiffAt ℝ ∞ (u v) p := by
  have := h.smooth hp
  unfold u
  fun_prop

theorem sm_z : ContDiffAt ℝ ∞ (z v) p := by
  have := h.smooth hp
  unfold z
  fun_prop

theorem sm_E : ContDiffAt ℝ ∞ (E v) p := by
  have := h.smooth hp
  unfold E w y u z
  fun_prop

theorem sm_J : ContDiffAt ℝ ∞ (J v) p := by
  have := h.smooth hp
  unfold J w y u z
  fun_prop

theorem sm_cross : ContDiffAt ℝ ∞ (cross v) p := by
  have := h.smooth hp
  unfold cross w y u z
  fun_prop

theorem Tw : Along p T (w v) (a v p*ang (y v) p+d v p*w v p+u v p^2-z v p^2) := by
  have he := (value (q := X) (h.sm_y hp)).unique
    (((h.coord hp X 2).sub (h.coord hp X 3)).divConst 2)
  apply (((h.coordT hp 2).add (h.coordT hp 3)).divConst 2).eq
  rw [show ang (y v) p = _ from he]
  simp only [equations,force,pack,speeds,Matrix.cons_val,March.dx,X,a,l,d,b,w,u,z]
  ring

theorem Ty : Along p T (y v) (a v p*ang (w v) p+(d v p-1)*y v p) := by
  have he := (value (q := X) (h.sm_w hp)).unique
    (((h.coord hp X 2).add (h.coord hp X 3)).divConst 2)
  apply (((h.coordT hp 2).sub (h.coordT hp 3)).divConst 2).eq
  rw [show ang (w v) p = _ from he]
  simp only [equations,force,pack,speeds,Matrix.cons_val,March.dx,X,a,l,d,b,y]
  ring

theorem Tu : Along p T (u v) (a v p*ang (z v) p+d v p*u v p-(1+w v p)*u v p+y v p*z v p) := by
  have he := (value (q := X) (h.sm_z hp)).unique
    (((h.coord hp X 4).sub (h.coord hp X 5)).divConst 2)
  apply (((h.coordT hp 4).add (h.coordT hp 5)).divConst 2).eq
  rw [show ang (z v) p = _ from he]
  simp only [equations,force,pack,speeds,Matrix.cons_val,March.dx,X,a,l,d,b,w,y,u,z]
  ring

theorem Tz : Along p T (z v) (a v p*ang (u v) p+d v p*z v p+w v p*z v p-y v p*u v p) := by
  have he := (value (q := X) (h.sm_u hp)).unique
    (((h.coord hp X 4).add (h.coord hp X 5)).divConst 2)
  apply (((h.coordT hp 4).sub (h.coordT hp 5)).divConst 2).eq
  rw [show ang (u v) p = _ from he]
  simp only [equations,force,pack,speeds,Matrix.cons_val,March.dx,X,a,l,d,b,w,y,u,z]
  ring

theorem Ta : Along p T (a v) (a v p*(d v p-1)) := (h.Tl hp).exp

theorem Td : Along p T (d v) (d v p*(2+d v p-E v p/2)) := (h.Tb hp).exp

end Slab

end
end Tidal.AreaWave
