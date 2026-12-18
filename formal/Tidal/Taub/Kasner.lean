import Tidal.Taub.Shapes

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

/-! The incoming Kasner exponents and speciality index in
expansion units. -/

def d (q : ℝ) := 1+q+q^2
def lo (q : ℝ) := -q/d q
def mid (q : ℝ) := (1+q)/d q
def hi (q : ℝ) := q*(1+q)/d q

theorem order {q : ℝ} (hq : 1 ≤ q) :
    lo q < 0 ∧ 0 < mid q ∧ mid q ≤ hi q ∧ hi q/mid q = q := by
  have := zero_lt_one.trans_le hq
  unfold lo mid hi d
  refine ⟨div_neg_of_neg_of_pos (by linarith) (by positivity),by positivity,?_,?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_left (by positivity) hq
  field_simp

theorem kasner {q : ℝ} (hq : 0 < q) :
    let x := lo q
    let y := mid q
    let z := hi q
    x+y+z = 1 ∧ x^2+y^2+z^2 = 1 ∧
      realIndex (x*(1-x)) (y*(1-y)) (z*(1-z)) = Ranks.Kasner q ∧
      (x*(1-x))^2+(y*(1-y))^2+(z*(1-z))^2 = 8*Ranks.Kasner q/27 := by
  have hh : 0 < d q := by unfold d; positivity
  have ha : lo q+mid q+hi q = 1 := by
    rw [lo,mid,hi,← add_div,← add_div,div_eq_one_iff_eq hh.ne',d]
    ring
  have hb : lo q*mid q+mid q*hi q+hi q*lo q = 0 := by
    unfold lo mid hi
    field_simp
    ring
  have hc : lo q*mid q*hi q ≠ 0 := by
    unfold lo mid hi
    simp [hq.ne',hh.ne',show 1+q ≠ 0 by positivity]
  refine ⟨ha,?_,?_,?_⟩
  · linear_combination (lo q+mid q+hi q+1)*ha-2*hb
  · rw [show lo q*(1-lo q) = -mid q*hi q by linear_combination hb-lo q*ha,
      show mid q*(1-mid q) = -hi q*lo q by linear_combination hb-mid q*ha,
      show hi q*(1-hi q) = -lo q*mid q by linear_combination hb-hi q*ha,
      kasner_index ha hb hc]
    unfold lo mid hi d Ranks.Kasner
    field_simp
    ring
  dsimp only [lo,mid,hi,d,Ranks.Kasner]
  field_simp
  ring

end
end Tidal.Taub
