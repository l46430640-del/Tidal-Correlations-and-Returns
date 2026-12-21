import Tidal.Snapshot.Determinant

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

def transverse (M : Mat) := √((turn M 0 2).re^2+(turn M 1 2).re^2)
def velocity (M : Mat) := -(turn M 1 2).re/transverse M
def gradient (M : Mat) := (turn M 0 2).re/transverse M
def first (M : Mat) : ℂ := gradient M*turn M 0 1-velocity M*turn M 1 1
def second (M : Mat) : ℂ := velocity M*turn M 0 1+gradient M*turn M 1 1

def scale (M : Mat) : ℂ :=
  (first M*turn M 2 2+velocity M*(transverse M:ℂ)^2)/
    (first M-velocity M*conj (turn M 2 2))

def decode (M : Mat) : Data :=
  let ν := ‖scale M‖
  let d := transverse M/ν
  let b := ((first M+velocity M*scale M)/(2*(ν:ℂ))).re
  let C := ((second M+2*gradient M*scale M)/(2*(ν:ℂ))).re
  ⟨phase M,velocity M,gradient M,ν,d,b,C,(1+d^2)/(4*b)⟩

namespace Fits
variable {a : Data} (h : Fits M a)
include h

theorem components :
    transverse M = a.ν*a.d ∧ velocity M = a.u ∧ gradient M = a.j := by
  have hp := mul_pos h.amplitude h.twist
  have ht : transverse M = a.ν*a.d := by
    have hs := h.speed
    rw [transverse,h.j,h.p,Complex.ofReal_re,Complex.ofReal_re,neg_sq,mul_pow (a.ν*a.d),mul_pow (a.ν*a.d),
      ← mul_add,add_comm (a.j^2),hs,mul_one,sqrt_sq hp.le]
  rw [velocity,gradient,h.p,h.j,ht,Complex.ofReal_re,Complex.ofReal_re,neg_neg,
    mul_div_cancel_left₀ _ hp.ne',mul_div_cancel_left₀ _ hp.ne']
  exact ⟨rfl,rfl,rfl⟩

theorem scale_eq : scale M = a.ν*a.z := by
  obtain ⟨ht,hp,hj⟩ := h.components
  rw [scale,first,ht,hp,hj,h.last,h.middle,h.left]
  exact h.recover

theorem exact_data : decode M = a := by
  obtain ⟨ht,hp,hj⟩ := h.components
  have hv : (a.ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.amplitude.ne'
  have he : ‖scale M‖ = a.ν := by rw [h.scale_eq,norm_mul,h.unit,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.amplitude]
  have hb : (first M+velocity M*scale M)/(2*(a.ν:ℂ)) = ↑a.b := by
    rw [first,hj,hp,h.left,h.middle,h.scale_eq,← Data.det,h.product.1]
    field_simp
    ring
  have hc : (second M+2*gradient M*scale M)/(2*(a.ν:ℂ)) = ↑a.C := by
    rw [second,hj,hp,h.left,h.middle,h.scale_eq,h.product.2]
    field_simp
    ring
  have hn : (1+a.d^2)/(4*a.b) = a.N := by
    rw [div_eq_iff (mul_pos (by norm_num) h.upper).ne']
    linarith only [h.constraint]
  unfold decode
  dsimp only
  rw [he,hb,hc,Complex.ofReal_re,Complex.ofReal_re,ht,mul_div_cancel_left₀ _ h.amplitude.ne',
    hn,h.angle,hp,hj]

end Fits

end
end Tidal.Snapshot
