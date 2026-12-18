import Tidal.Taub.Kasner

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame Tides
open scoped Classical Matrix

/-! The ordered vacuum Kasner circle, including its double root.
The excluded point (0,0,1) is handled before forming any ratio. -/

theorem classify {x y z : ℝ} (h₁ : x+y+z = 1)
    (h₂ : x^2+y^2+z^2 = 1) (h₃ : x ≤ y) (h₄ : y ≤ z) :
    (x = 0 ∧ y = 0 ∧ z = 1) ∨
      ∃! q : ℝ, 1 ≤ q ∧ x = lo q ∧ y = mid q ∧ z = hi q := by
  by_cases hz : z = 1
  · exact .inl ⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg x],hz⟩
  have hz' : z < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg x,sq_nonneg y]) hz
  have hy : 0 < y := by linarith
  let q := z/y
  have hq : 1 ≤ q := (one_le_div hy).mpr h₄
  have hq' := zero_lt_one.trans_le hq
  have he : q*y = z := div_mul_cancel₀ _ hy.ne'
  have hs : x*y+y*z+z*x = 0 := by linear_combination (x+y+z+1)/2*h₁ - h₂/2
  have ha : 1+q = d q*y := by
    apply mul_right_cancel₀ hy.ne'
    unfold d
    linear_combination hs - (y+z)*h₁ + (1-z-q*y-y)*he
  have hd : 0 < d q := by unfold d; positivity
  have hb : y = mid q := (eq_div_iff hd.ne').mpr ((mul_comm ..).trans ha.symm)
  have hc : z = hi q := by rw [← he,hb,mid,hi,mul_div_assoc]
  have hx : x = lo q := by linarith only [hb,hc,h₁,(kasner hq').1]
  refine .inr ⟨q,⟨hq,hx,hb,hc⟩,fun r hr => ?_⟩
  exact (order hr.1).2.2.2.symm.trans (by rw [← hr.2.2.2,← hr.2.2.1])

theorem range {q : ℝ} (hq : 1 ≤ q) :
    Ranks.Kasner q ∈ Ioc (0:ℝ) 1 ∧ (Ranks.Kasner q = 1 ↔ q = 1) := by
  let u := q*(1+q)
  have hu : 0 < u := by unfold u; have := zero_lt_one.trans_le hq; positivity
  change 27*u^2/(4*(1+u)^3) ∈ Ioc (0:ℝ) 1 ∧ (27*u^2/(4*(1+u)^3) = 1 ↔ _)
  have hh : 4*(1+u)^3-27*u^2 = (u-2)^2*(4*u+1) := by ring
  refine ⟨⟨by positivity,(div_le_one (by positivity)).mpr (sub_nonneg.mp (hh.symm ▸
    (show 0 ≤ (u-2)^2*(4*u+1) by positivity)))⟩,?_⟩
  rw [div_eq_one_iff_eq (by positivity),eq_comm,← sub_eq_zero,hh,
    mul_eq_zero,or_iff_left (by positivity),sq_eq_zero_iff,sub_eq_zero]
  unfold u
  constructor
  · intro he
    nlinarith
  rintro rfl
  norm_num

end
end Tidal.Taub
