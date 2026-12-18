import Tidal.Taub.Tide
import Tidal.Pencil.Levels

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

open Tides

/-! Either ordering of the transverse axes gives the same curve.
u=0 is the maximum of the first orbit length. -/

structure Transition (m : Profile) (q k a b : ℝ) : Prop extends Pencil.Shape q k a b where
  axis : m.N = a ∨ m.N = b
  center : m.h = 0

namespace Transition
variable {m : Profile} {q k a b : ℝ} (e : Transition m q k a b)
include e

theorem product_eq : m.N*(1-m.N) = k^2 := by
  rw [← e.product]
  rcases e.axis with ha|hb
  · rw [ha]; linear_combination -a*e.sum
  rw [hb]; linear_combination -b*e.sum

theorem momentum : m.P = 2*k ∨ m.P = -(2*k) := by
  apply eq_or_eq_neg_of_sq_eq_sq
  linarith only [e.product_eq,m.vacuum]

theorem angular : m.z^2 = 1 := by simpa [e.center] using m.unit

theorem profile (u : ℝ) :
    m.c u = cosh (2*k*u) ∧ m.y u = k*tanh (2*k*u) ∧
      m.zeta u = m.P*m.z/(2*cosh (2*k*u)) := by
  rcases e.momentum with hp|hp <;>
    simp [Profile.c,Profile.d,Profile.h₁,Profile.z₁,Profile.y,Profile.zeta,e.center,
      hp,cosh_neg,sinh_neg,tanh_eq_sinh_div_cosh] <;> constructor <;> ring

theorem norm (u : ℝ) : Complex.normSq (m.Z u) = a*b := by
  rw [e.product,← e.product_eq,← m.radius u]
  simp [Complex.normSq_apply,Profile.Z,sq]

theorem nz (u : ℝ) : (m.Z u).im ≠ 0 := by
  have hp : m.P ≠ 0 := by
    exact e.momentum.elim (fun he => he.trans_ne (mul_pos two_pos e.radius).ne')
      (fun he => he.trans_ne (neg_ne_zero.mpr (mul_pos two_pos e.radius).ne'))
  have hz : m.z ≠ 0 := by intro h; simpa [h] using e.angular
  change m.zeta u ≠ 0
  rw [(e.profile u).2.2]
  exact div_ne_zero (mul_ne_zero hp hz) (mul_pos two_pos (cosh_pos _)).ne'

theorem bounds (u : ℝ) : m.y u ∈ Ioo (-k) k := by
  have he := m.radius u
  rw [e.product_eq] at he
  have hz : m.zeta u ≠ 0 := e.nz u
  exact abs_lt.mp (by
    apply lt_of_pow_lt_pow_left₀ 2 e.radius.le
    rw [sq_abs]
    linarith only [he,sq_pos_of_ne_zero hz])

theorem dy (u : ℝ) : HasDerivAt m.y (2*m.zeta u^2) u ∧ 0 < 2*m.zeta u^2 := by
  refine ⟨?_,mul_pos two_pos (sq_pos_of_ne_zero (e.nz u))⟩
  convert! (((m.dh u).1.const_mul m.P).div_const 2) using 1
  unfold Profile.zeta
  ring

theorem monotone : StrictMono m.y := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(e.dy u).1.deriv]
  exact (e.dy u).2

theorem onto {v : ℝ} (hv : v ∈ Ioo (-k) k) : ∃! u, m.y u = v := by
  let x := (k+v)/(k-v)
  have hp : 0 < k+v := by linarith only [hv.1]
  have hm : 0 < k-v := sub_pos.mpr hv.2
  have hx : 0 < x := div_pos hp hm
  have hk := e.radius
  suffices h : m.y (log x/(4*k)) = v from
    ⟨_,h,fun _ hu => e.monotone.injective (hu.trans h.symm)⟩
  rw [(e.profile _).2.1,tanh_eq,
    show 2*k*(log x/(4*k)) = log x/2 by field_simp; ring,exp_neg]
  all_goals
    have he : exp (log x/2)^2 = x := by rw [sq,← exp_add,add_halves,exp_log hx]
    have hf : exp (log x/2)^2*(k-v) = k+v := by rw [he]; exact div_mul_cancel₀ _ hm.ne'
    field_simp
    linarith only [hf]

theorem S_eq (u : ℝ) : S (m.state u) = Cuts.pulse a b (m.Z u) := by
  rw [m.index]
  rcases e.axis with ha|hb
  · rw [ha,show 1-a = b by linarith only [e.sum]]
  rw [hb,show 1-b = a by linarith only [e.sum]]
  simp only [Cuts.pulse,Cuts.traces]
  ring

end Transition

end
end Tidal.Taub
