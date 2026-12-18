import Tidal.Data.Slice

open Set Filter Topology Real
namespace Tidal.Data
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Intrinsic scalar variation and normalization of the perturbation.
Killing directions are specified in the fixed coordinate basis. -/

open Flux Axis
variable {u : Base} {r x : ℝ}

/-- The vacuum constraint expression for minus the scalar curvature. -/
def defect (K : Fin 3 → Fin 3 → ℝ) :=
  (K 0 0 + K 1 1 + K 2 2)^2 - ((K 0 0)^2+(K 1 1)^2+(K 2 2)^2+
    2*((K 0 1)^2+(K 0 2)^2+(K 1 2)^2))

theorem scalar (u : Base) (l r ε x : ℝ) :
    defect (k u l r ε x) = F u x^2 / (2*ell u^2) := by
  have he := ell_pos u
  have hn := density_pos l r ε x
  have hm (i j : Fin 3) : k u l r ε x i j = (doubled u l r ε x).entry i j / (2*ell u) := by
    rw [eq_div_iff (by positivity),mul_comm,matrix]
  unfold defect
  simp [hm,doubled,Sym.entry]
  field_simp
  linear_combination -8*(density l r ε x)^2*polar u x

theorem varying (hp : u 1 ≠ 0) (l r ε : ℝ) :
    defect (k u l r ε 0) < defect (k u l r ε (π/2)) := by
  have := ell_pos u
  simp only [scalar,F,sin_zero,sin_pi_div_two,mul_one,mul_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div]
  exact div_pos (sq_pos_of_ne_zero hp) (by positivity)

/-- Normalized alternating contraction of the covariant derivative
of a Killing field with the two generators. Its frame components
are constant along the slice in the B direction except for X;
that derivative has zero normal component. -/
def twistForm (u : Base) (c l r ε x a b : ℝ) :=
  let g := gamma (start u l r ε x)
  area u * ((a+Q u c x*b)*(g O X B+g B X O) +
    (area u*b)*(g O Y B+g B Y O)) / ell u

theorem fixed_twist (u : Base) (c l r ε x a b : ℝ) : twistForm u c l r ε x a b = b := by
  have := area_pos u
  have := twist_pos u
  simp only [twistForm,gamma,start,ell,width]
  field_simp
  ring

theorem generator (u : Base) (l r ε x : ℝ) :
    k u l r ε x 0 0 = -P u x/(2*ell u) := by
  rw [eq_div_iff (mul_pos two_pos (ell_pos u)).ne',mul_comm,matrix]
  rfl

def expansion (u : Base) (l r ε x : ℝ) := k u l r ε x 0 0 + k u l r ε x 1 1

theorem area_rate (u : Base) (l r ε x : ℝ) :
    expansion u l r ε x = density l r ε x/ell u := by
  simp [expansion,k,space,start,gamma]
  ring

theorem change (u : Base) (l r ε x : ℝ) :
    log (expansion u l r ε x) - log (expansion u l r 0 x) = ε*bump r x := by
  rw [area_rate,area_rate,log_div (density_pos ..).ne' (ell_pos u).ne',
    log_div (density_pos ..).ne' (ell_pos u).ne']
  simp only [density,log_exp]
  ring

theorem supported (hr : 0 < r) (hx : -r < sin x) (u : Base) (l ε : ℝ) :
    k u l r ε x = k u l r 0 x := by
  have he := off hr hx
  funext i j
  apply mul_left_cancel₀ (show 2*ell u ≠ 0 from (mul_pos two_pos (ell_pos u)).ne')
  simp only [matrix,doubled,cross,flat he,density,he.eq_of_nhds,mul_zero,add_zero]

theorem amplitude (hr : 0 < r) (hx : sin x < -2*r) (u : Base) (l ε : ℝ) :
    log (expansion u l r ε x) - log (expansion u l r 0 x) = ε := by
  rw [change,(on_plateau hr hx).eq_of_nhds,mul_one]

end
end Tidal.Data
