import Tidal.Taub.Label

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

/-! Type II with a choice of initial slice. The endpoints
z=0 include both Kasner ends of the same family. -/

structure Profile where
  N : ℝ
  P : ℝ
  h : ℝ
  z : ℝ
  pos : 0 < N
  vacuum : 4*N*(1-N) = P^2
  unit : h^2+z^2 = 1

namespace Profile
variable (m : Profile) (u : ℝ)

def c := cosh (m.P*u)+m.h*sinh (m.P*u)
def d := sinh (m.P*u)+m.h*cosh (m.P*u)
def h₁ := m.d u/m.c u
def z₁ := m.z/m.c u
def y := m.P*m.h₁ u/2
def zeta := m.P*m.z₁ u/2
def Z : ℂ := ⟨m.y u,m.zeta u⟩

theorem initial :
    m.c 0 = 1 ∧ m.d 0 = m.h ∧ m.h₁ 0 = m.h ∧ m.z₁ 0 = m.z := by
  simp [c,d,h₁,z₁]

theorem positive : 0 < m.c u := by
  have hh : |m.h| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
    (by linarith only [m.unit,sq_nonneg m.z])
  have hs : |sinh (m.P*u)| < cosh (m.P*u) := by
    apply lt_of_pow_lt_pow_left₀ 2 (cosh_pos _).le
    rw [sq_abs,cosh_sq]
    linarith
  have hp : |m.h*sinh (m.P*u)| < cosh (m.P*u) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans_lt hs
  unfold c
  linarith only [(abs_lt.mp hp).1]

theorem circle : m.d u^2+m.z^2 = m.c u^2 := by
  unfold c d
  linear_combination m.unit+(m.h^2-1)*cosh_sq_sub_sinh_sq (m.P*u)

theorem unit_at : m.h₁ u^2+m.z₁ u^2 = 1 := by
  rw [h₁,z₁,div_pow,div_pow,← add_div,m.circle,div_self (pow_ne_zero _ (m.positive u).ne')]

theorem radius : m.y u^2+m.zeta u^2 = m.N*(1-m.N) := by
  rw [y,zeta]
  linear_combination m.P^2/4*m.unit_at u-m.vacuum/4

theorem dc : HasDerivAt m.c (m.P*m.d u) u ∧ HasDerivAt m.d (m.P*m.c u) u := by
  have he := (hasDerivAt_id' u).const_mul m.P
  constructor
  · convert! he.cosh.add (he.sinh.const_mul m.h) using 1
    unfold d
    ring
  convert! he.sinh.add (he.cosh.const_mul m.h) using 1
  unfold c
  ring

theorem dh : HasDerivAt m.h₁ (m.P*m.z₁ u^2) u ∧
    HasDerivAt m.z₁ (-m.P*m.z₁ u*m.h₁ u) u := by
  obtain ⟨hc,hd⟩ := m.dc u
  have hp := m.positive u
  constructor
  · convert! hd.div hc hp.ne' using 1
    rw [z₁]
    field_simp
    linear_combination m.P*m.circle u
  convert! (hasDerivAt_const u m.z).div hc hp.ne' using 1
  rw [h₁,z₁]
  ring

def state : Polar := ⟨m.N,1,0,m.P,0,0,m.h₁ u,m.z₁ u⟩

theorem valid : (m.state u).valid :=
  ⟨m.pos,by simp [state,m.vacuum],m.unit_at u⟩

theorem flow : Differentiates m.state (m.state u).flow u := by
  have h (x : ℝ) := hasDerivAt_const u x
  constructor
  all_goals simp [state,Polar.flow]
  all_goals first | exact h _ | exact (m.dh u).1 | simpa using (m.dh u).2

theorem ricci : Vacuum (m.state u).jet := (Polar.equations (m.valid u)).vacuum

end Profile

end
end Tidal.Taub
