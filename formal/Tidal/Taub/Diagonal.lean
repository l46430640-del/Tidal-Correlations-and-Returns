import Tidal.Taub.Classification

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame Tides
open scoped Classical Matrix

open Instant Axis

variable {q : ℝ} (hq : 0 < q)

/-- A zero structure constant specializes the same vacuum coframe
to Bianchi I; q = 1 is allowed. -/
def diagonal : Profile where
  N := α q
  P := 2*κ q
  h := -1
  z := 0
  pos := by unfold α κ; positivity
  vacuum := by unfold α κ; field_simp; ring
  unit := by norm_num

def left (u : ℝ) := (diagonal hq).vol u/(1+κ q)

theorem exponents :
    (1+κ q)*lo q = -κ q ∧ (1+κ q)*hi q = α q+κ q ∧
    (1+κ q)*mid q = 1-α q+κ q := by
  unfold lo mid hi d α κ
  have hp : 0 < 1+q+q^2 := by nlinarith [sq_nonneg (q+1/2)]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem factors (u : ℝ) :
    let m := diagonal hq
    m.y u = -κ q ∧ m.Z u = -(κ q:ℂ) ∧
    m.a u = exp (-(κ q*u)) ∧ m.vol u = exp (-((1+κ q)*u)) := by
  have hc : (diagonal hq).c u = exp (-(2*κ q*u)) := by
    rw [Profile.c,show (diagonal hq).h = -1 from rfl,neg_one_mul]
    change cosh (2*κ q*u) + -sinh (2*κ q*u) = _
    rw [cosh_eq,sinh_eq]; ring
  have hd : (diagonal hq).d u = -(diagonal hq).c u := by
    simp [Profile.d,Profile.c,diagonal,add_comm]
  have ha : (diagonal hq).a u = exp (-(κ q*u)) := by
    rw [Profile.a,hc,show -(2*κ q*u) = -(κ q*u)+ -(κ q*u) by ring,exp_add,← sq,
      Real.sqrt_sq (exp_pos _).le]
  have hy : (diagonal hq).y u = -κ q := by
    rw [Profile.y,Profile.h₁,hd,neg_div,div_self ((diagonal hq).positive u).ne']
    change 2*κ q * -1 / 2 = _
    ring
  refine ⟨hy,?_,ha,?_⟩
  · apply Complex.ext
    · simpa only [Profile.Z,Complex.neg_re,Complex.ofReal_re] using hy
    simp [Profile.Z,Profile.zeta,Profile.z₁,diagonal]
  rw [Profile.vol,Profile.b,ha,← exp_add]
  congr 1
  ring

theorem clock (u : ℝ) :
    0 < left hq u ∧ HasDerivAt (left hq) (-(diagonal hq).vol u) u := by
  have hk : 0 < κ q := by unfold κ; positivity
  refine ⟨div_pos ((diagonal hq).volpos u) (by positivity),?_⟩
  convert! ((diagonal hq).db u 1).div_const (1+κ q) using 1
  rw [(factors hq u).1,Profile.vol]
  field_simp
  ring

end
end Tidal.Taub
