import Tidal.Entropy.Shannon

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}


/-! The two linear factors of the pulled-back Gauss density obey
the same recursion. Normalize each at the actual tail of the word. -/

structure Line where
  q : ℝ
  p : ℝ
  pos : 0 < q
  nonneg : 0 ≤ p
  order : p ≤ q

namespace Line
variable (D E : Line)

def atPoint (t : ℝ) := D.q+D.p*t

theorem positive (ht : 0 ≤ t) : 0 < D.atPoint t :=
  add_pos_of_pos_of_nonneg D.pos (mul_nonneg D.nonneg ht)

def step (d : ℕ+) : Line where
  q := D.q*d+D.p
  p := D.q
  pos := add_pos_of_pos_of_nonneg (mul_pos D.pos (by positivity)) D.nonneg
  nonneg := D.pos.le
  order := (le_mul_of_one_le_right D.pos.le
    (show (1:ℝ) ≤ d by exact_mod_cast Nat.succ_le_of_lt d.pos)).trans
      (le_add_of_nonneg_right D.nonneg)

theorem step_at (d : ℕ+) (ht : 0 ≤ t) :
    (D.step d).atPoint t = D.atPoint (gaussInv d t) * ((d:ℝ)+t) := by
  have hd : 0 < (d:ℝ) := by positivity
  unfold atPoint gaussInv step
  dsimp
  field_simp
  ring

def middle (hy : 0 ≤ y) : Line where
  q := E.atPoint y*D.q + D.atPoint y*E.q
  p := E.atPoint y*D.p + D.atPoint y*E.p
  pos := add_pos (mul_pos (E.positive hy) D.pos) (mul_pos (D.positive hy) E.pos)
  nonneg := add_nonneg (mul_nonneg (E.positive hy).le D.nonneg)
    (mul_nonneg (D.positive hy).le E.nonneg)
  order := add_le_add (mul_le_mul_of_nonneg_left D.order (E.positive hy).le)
    (mul_le_mul_of_nonneg_left E.order (D.positive hy).le)

theorem middle_at (hy : 0 ≤ y) (t : ℝ) :
    (D.middle E hy).atPoint t = E.atPoint y*D.atPoint t+D.atPoint y*E.atPoint t := by
  simp only [atPoint,middle]
  ring

def factor (y t : ℝ) := D.atPoint y * E.atPoint y / (D.atPoint t * E.atPoint t)
def mass (y : ℝ) := ∫ t in Ioo (0:ℝ) 1, D.factor E y t

theorem continuous (y : ℝ) : ContinuousOn (D.factor E y) (Icc 0 1) := by
  unfold factor
  have hf (A : Line) : Continuous A.atPoint := by unfold atPoint; fun_prop
  exact continuousOn_const.div ((hf D).mul (hf E)).continuousOn
    fun _ ht => (mul_pos (D.positive ht.1) (E.positive ht.1)).ne'

theorem integrable (y : ℝ) : IntegrableOn (D.factor E y) (Ioo 0 1) :=
  (D.continuous E y).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem square (y : ℝ) : D.mass D y = (D.atPoint y)^2/(D.q*(D.q+D.p)) := by
  let F := fun t => D.atPoint y^2*t/(D.q*D.atPoint t)
  have hq := D.pos
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt F (D.factor D y t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hh := D.positive ht.1
    have he := hasDerivAt_id' t
    convert! (he.const_mul (D.atPoint y^2)).div
      (((he.const_mul D.p).const_add D.q).const_mul D.q)
      (mul_pos D.pos hh).ne' using 1
    unfold factor
    unfold atPoint at hh ⊢
    field_simp
    ring
  have hc : ContinuousOn (D.factor D y) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact D.continuous D y
  rw [mass,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [F,atPoint]
end Line

end
end Tidal.WordEnergy
