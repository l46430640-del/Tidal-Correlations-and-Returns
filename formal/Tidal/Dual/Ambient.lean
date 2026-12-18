import Tidal.Dual.Polar

open Set Filter Topology Real
namespace Tidal.Dual
noncomputable section
open Tidal.Frame Turn
open scoped Classical

/-! The hyperboloid model turns the wave equation into ordinary
differentiation followed by removal of a single normal component. -/

abbrev Vec := ℝ × ℝ × ℝ
def lorentz (v w : Vec) := v.1*w.1 - v.2.1*w.2.1 - v.2.2*w.2.2

def P (s x : ℝ) : Vec := (cosh s,cos x*sinh s,sin x*sinh s)
def radial (s x : ℝ) : Vec := (sinh s,cos x*cosh s,sin x*cosh s)
def angular (s x : ℝ) : Vec := (0,-sin x*sinh s,cos x*sinh s)

theorem image (s x : ℝ) :
    let z := map s x
    (time z, north z, east z) = P s x := by
  obtain ⟨a,b,c⟩ := hyperboloid s x
  exact Prod.ext a (Prod.ext b c)

theorem metric (s x : ℝ) :
    lorentz (P s x) (P s x) = 1 ∧
    lorentz (radial s x) (P s x) = 0 ∧
    lorentz (radial s x) (radial s x) = -1 ∧
    lorentz (radial s x) (angular s x) = 0 ∧
    lorentz (angular s x) (angular s x) = -sinh s^2 := by
  simp only [lorentz,P,radial,angular]
  refine ⟨?_,?_,?_,by ring,?_⟩
  · linear_combination cosh_sq_sub_sinh_sq s - sinh s^2*sin_sq_add_cos_sq x
  · linear_combination -cosh s*sinh s*sin_sq_add_cos_sq x
  · linear_combination -cosh_sq_sub_sinh_sq s - cosh s^2*sin_sq_add_cos_sq x
  linear_combination -sinh s^2*sin_sq_add_cos_sq x

theorem dP {s : ℝ → ℝ} {p t : ℝ} (h : HasDerivAt s p t) (x : ℝ) :
    HasDerivAt (fun u => P (s u) x) (p • radial (s t) x) t := by
  convert! h.cosh.prodMk ((h.sinh.const_mul (cos x)).prodMk (h.sinh.const_mul (sin x))) using 1
  ext <;> simp [radial] <;> ring

theorem radial_deriv {s : ℝ → ℝ} {p t : ℝ} (h : HasDerivAt s p t) (x : ℝ) :
    HasDerivAt (fun u => radial (s u) x) (p • P (s t) x) t := by
  convert! h.sinh.prodMk ((h.cosh.const_mul (cos x)).prodMk (h.cosh.const_mul (sin x))) using 1
  ext <;> simp [P] <;> ring

theorem xP (s x : ℝ) : HasDerivAt (P s) (angular s x) x :=
  (hasDerivAt_const x _).prodMk (((hasDerivAt_cos x).mul_const (sinh s)).prodMk
    ((hasDerivAt_sin x).mul_const (sinh s)))

theorem xxP (s x : ℝ) : HasDerivAt (angular s)
    (sinh s^2 • P s x - (sinh s*cosh s) • radial s x) x := by
  convert! (hasDerivAt_const x (0:ℝ)).prodMk
    (((hasDerivAt_sin x).neg.mul_const (sinh s)).prodMk
      ((hasDerivAt_cos x).mul_const (sinh s))) using 1
  ext <;> simp [P,radial]
  · ring
  · linear_combination -cos x*sinh s * cosh_sq_sub_sinh_sq s
  linear_combination -sin x*sinh s * cosh_sq_sub_sinh_sq s

end
end Tidal.Dual
