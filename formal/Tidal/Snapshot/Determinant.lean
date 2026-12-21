import Tidal.Snapshot.Phase

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

/-- Polarization phase and radial variables in units of √E. -/
structure Data where
  z : ℂ
  u : ℝ
  j : ℝ
  ν : ℝ
  d : ℝ
  b : ℝ
  C : ℝ
  N : ℝ

namespace Data
variable (a : Data)

def left : ℂ := a.ν*(2*(a.C*a.u+a.b*a.j)-3*a.z*a.u*a.j)
def middle : ℂ := a.ν*(2*(a.C*a.j-a.b*a.u)+a.z*(1-3*(a.j:ℂ)^2))
def last : ℂ := a.ν*(a.z-2*a.N*a.u)
def det : ℂ := a.j*a.left-a.u*a.middle
def den : ℂ := a.det-a.u*conj a.last

end Data

structure Fits (M : Mat) (a : Data) : Prop where
  angle : phase M = a.z
  unit : ‖a.z‖ = 1
  speed : a.u^2+a.j^2 = 1
  amplitude : 0 < a.ν
  twist : 0 < a.d
  upper : 0 < a.b
  lapse : 0 < a.N
  constraint : 4*a.N*a.b = 1+a.d^2
  j : turn M 0 2 = Complex.ofReal (a.ν*a.d*a.j)
  p : turn M 1 2 = Complex.ofReal (-(a.ν*a.d*a.u))
  left : turn M 0 1 = a.left
  middle : turn M 1 1 = a.middle
  last : turn M 2 2 = a.last

namespace Fits
variable {a : Data} (h : Fits M a)
include h

theorem product :
    a.det = a.ν*(2*(a.b:ℂ)-a.u*a.z) ∧
    (a.u:ℂ)*a.left+a.j*a.middle = 2*a.ν*(a.C-a.j*a.z) := by
  have he : (a.u:ℂ)^2+(a.j:ℂ)^2 = 1 := by exact_mod_cast h.speed
  unfold Data.det Data.left Data.middle
  constructor
  · linear_combination 2*a.ν*a.b*he
  linear_combination a.ν*(2*a.C-3*a.j*a.z)*he

theorem denominator :
    2*a.N*a.den = Complex.ofReal (a.ν*(a.d^2+‖2*(a.N:ℂ)*a.u-a.z‖^2)) := by
  have hv : 4*(a.N:ℂ)*a.b = 1+(a.d:ℂ)^2 := by exact_mod_cast h.constraint
  have hz : conj a.z*a.z = 1 := by rw [Complex.conj_mul',h.unit,Complex.ofReal_one,one_pow]
  rw [Data.den,h.product.1,Data.last]
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,← Complex.conj_mul',
    map_mul,map_sub,Complex.conj_ofReal,map_ofNat]
  linear_combination a.ν*hv-a.ν*hz

theorem nonzero : a.den ≠ 0 := by
  have he := h.denominator
  have hd := h.twist
  have hp := h.amplitude
  intro ha
  rw [ha,mul_zero,eq_comm,Complex.ofReal_eq_zero] at he
  exact (ne_of_gt (by positivity)) he

theorem recover :
    (a.det*a.last+(a.u:ℂ)*(↑(a.ν*a.d):ℂ)^2)/a.den = a.ν*a.z := by
  have hv : 4*(a.N:ℂ)*a.b = 1+(a.d:ℂ)^2 := by exact_mod_cast h.constraint
  have hz : conj a.z*a.z = 1 := by rw [Complex.conj_mul',h.unit,Complex.ofReal_one,one_pow]
  rw [div_eq_iff h.nonzero,Data.den,h.product.1,Data.last]
  simp only [map_mul,map_sub,Complex.conj_ofReal,map_ofNat,Complex.ofReal_mul]
  linear_combination -(a.ν:ℂ)^2*a.u*hv+(a.ν:ℂ)^2*a.u*hz

end Fits

end
end Tidal.Snapshot
