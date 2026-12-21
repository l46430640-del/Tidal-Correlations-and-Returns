import Tidal.Amplify.Source

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Amplify
noncomputable section
open scoped NNReal

open Weighted Real AreaWave
open scoped ContDiff ENat
variable {U Z J C E w x : ℝ} {k : ℕ} {f g : Row}

def ratio (f g : Row) (x y : ℝ) := exp (f y 0-g x 0)-1

def gain (k : ℕ) (C E : ℝ) := (expCost k+1)*(C+1)*E

theorem speed_diff (f g : Row) (x y : ℝ) (i : Fin 6) :
    vel f i y-vel g i x = ratio f g x y * vel g i x := by
  have he : exp (f y 0 - g x 0)*exp (g x 0) = exp (f y 0) := by
    rw [← exp_add,sub_add_cancel]
  fin_cases i <;> simp [vel,speeds,ratio,mul_neg,sub_mul,he] <;> ring

theorem speed_size (g : Row) (x : ℝ) (i : Fin 6) : |vel g i x| ≤ exp (g x 0) := by
  fin_cases i <;> simp [vel,speeds,abs_of_pos (exp_pos _),(exp_pos _).le]

theorem Background.speeds (h : Background w k x C U Z J g) (hi : Input C U Z J E)
    (hd : Delta w k x E f g) (i : Fin 6) :
    Control w k x (ratio f g x) (gain k C E) ∧
    Control w k x (fun y => vel f i y-vel g i x) (gain k C E) := by
  have he : Control w k x (ratio f g x) (expCost k*E) :=
    (h.fixed_delta hd (i := 0) (by decide)).perturb hi.small
  have hc := hi.large
  have hx := hi.err
  have hu := expCost_pos k
  have hv := (speed_size g x i).trans h.light
  have ht : expCost k*E ≤ (expCost k+1)*E := by gcongr; linarith
  rw [gain,mul_right_comm]
  constructor
  · exact he.mono (ht.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))))
  · have hh := mul_le_mul ht (hv.trans (le_add_of_nonneg_right zero_le_one))
      (abs_nonneg _) (by positivity)
    rw [mul_comm (expCost k*E)] at hh
    apply ((he.scale (vel g i x)).mono hh).cong
    filter_upwards with y; rw [speed_diff,mul_comm]

theorem Input.comm (hi : Input C U Z J E) (hw : 0 < w) (he : E ≤ w) (k : ℕ) :
    2^k*((gain k C E+gain k C E)*(E/w))+2^k*(gain k C E*(C*Exposure.coeff U Z J)) ≤
      (C+2)*unitCost k C U Z J E := by
  have hq : 2^k*gain k C E*Exposure.coeff U Z J = unitCost k C U Z J E := by
    unfold gain unitCost factor; ring
  have hc := hi.large
  have hx := hi.err
  have hu := expCost_pos k
  have ha : 0 ≤ gain k C E := by unfold gain; positivity
  have hh := mul_le_mul_of_nonneg_left (((div_le_one hw).mpr he).trans hi.cost)
    (show 0 ≤ 2^k*(gain k C E+gain k C E) by positivity)
  rw [← hq]
  linarith only [hh]

end
end Tidal.Amplify
