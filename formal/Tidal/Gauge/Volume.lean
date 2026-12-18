import Tidal.Optics.Weights
import Tidal.Vacuum.Observer
import Tidal.Spectrum.Ratio

open Set Filter Topology Real
namespace Tidal.Gauge
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Boost
open scoped Matrix Classical

/-! No alignment or orientation is prescribed for the three freely
chosen axes. The imaginary part of the bivector contraction is their
oriented four-volume with the timelike leg. -/

def Ortho (e : Axis → Four) :=
  ∀ i j, Frame.inner (e i) (e j) = if i = j then sign j else 0

def pair (p q r s : Four) := ∑ i, wedge p q i*wedge r s i

theorem real_pair (p q r s : Four) :
    (pair p q r s).re =
      Frame.inner p s * Frame.inner q r - Frame.inner p r * Frame.inner q s := by
  simp [pair,Fin.sum_univ_succ,wedge,space,plus,minus,Frame.inner]
  ring

theorem cycle (p q r s : Four) : (pair p q r s).im = (pair q r p s).im := by
  simp [pair,Fin.sum_univ_succ,wedge,space,plus,minus]
  ring

theorem repeat_leg (p q s : Four) : (pair p p q s).im = 0 := by
  simp [pair,wedge,mul_comm]

def timed (e : Axis → Four) : Mat := Matrix.of fun i => wedge (e (space i)) (e O)
def area (e : Axis → Four) : Mat := Matrix.of fun i => wedge (e (plus i)) (e (minus i))
def orientation (e : Axis → Four) := (pair (e X) (e Y) (e B) (e O)).im

variable {e : Axis → Four} (h : Ortho e)
include h

theorem orthogonal : (timed e)ᵀ*timed e = 1 := by
  unfold Ortho at h
  rw [mul_eq_one_comm]
  ext i j : 1
  simp only [Matrix.mul_apply,Matrix.transpose_apply,timed,Matrix.of_apply,contraction,
    h,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [space,sign]

theorem mixed (i j : Fin 3) :
    (area e * (timed e)ᵀ) i j = if i = j then Complex.I * orientation e else 0 := by
  change pair (e (plus i)) (e (minus i)) (e (space j)) (e O) = _
  apply Complex.ext
  · rw [real_pair,h,h,h,h]
    fin_cases i <;> fin_cases j <;> simp [space,plus,minus]
  fin_cases i <;> fin_cases j <;> simp [space,plus,minus,orientation]
  all_goals first | rw [cycle,repeat_leg] | rw [cycle,cycle,repeat_leg] |
    exact (cycle (e X) (e Y) _ _).symm | exact cycle (e B) (e X) _ _

theorem hodge : area e = (Complex.I * (orientation e:ℂ)) • timed e := by
  have he : area e * (timed e)ᵀ = (Complex.I * (orientation e:ℂ)) • (1:Mat) := by
    ext i j : 1
    rw [mixed h,Matrix.smul_apply,Matrix.one_apply]
    split <;> simp
  calc
    _ = area e * (timed e)ᵀ * timed e := by rw [mul_assoc,orthogonal h,mul_one]
    _ = _ := by rw [he,Matrix.smul_mul,one_mul]

theorem dichotomy : orientation e = 1 ∨ orientation e = -1 := by
  have he : ((area e * (area e)ᵀ) 0 0).re = -1 := by
    change (pair (e Y) (e B) (e Y) (e B)).re = _
    rw [real_pair,h,h,h,h]
    simp [sign]
  rw [hodge h,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    mul_eq_one_comm.mp (orthogonal h)] at he
  simp [Complex.mul_re,Complex.mul_im] at he
  apply eq_or_eq_neg_of_sq_eq_sq
  nlinarith

def axes : Fin 4 → Axis := ![O,X,Y,B]

omit h in
theorem determinant (e : Axis → Four) :
    Matrix.det (Matrix.of fun i j => e (axes i) (axes j)) = orientation e := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Matrix.det_fin_three,Fin.sum_univ_succ,axes,Fin.succAbove,orientation,pair,
    wedge,space,plus,minus]
  ring!

end
end Tidal.Gauge
