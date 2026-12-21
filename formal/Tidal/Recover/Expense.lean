import Tidal.Recover.Low
import Tidal.Recover.Difference

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Landing
open Collar hiding cut
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}

def price (k : ℕ) (C : ℝ) := 2^k*(expCost k*C)
def work (k : ℕ) (C : ℝ) := 2^k*((expCost k+1)*(2^k*C+2^k*C))
def budget (k : ℕ) (C : ℝ) := 1+2*price k C+work k C

theorem exp_pair {f : ℝ → ℝ} (h : Control 1 k x f A) (ha : A ≤ 1) :
    Control 1 k x (fun y => exp (-f y)-1) (expCost k*A) ∧
    Control 1 k x (fun y => exp (-f y)) (expCost k+1) := by
  have hh := h.scale (-1)
  simp only [abs_neg,abs_one,one_mul,neg_one_mul] at hh
  have ht := hh.perturb ha
  refine ⟨ht,?_⟩
  have he := ht.add (Control.const 1)
  rw [abs_one] at he
  apply (he.mono (add_le_add_left (mul_le_of_le_one_right (expCost_pos _).le ha) _)).cong
  filter_upwards with y; simp

theorem Low.correction (hl : Low o κ c θ k C) (hf : Control 1 k x (cut (df g o κ θ) s) H)
    (hh : H ≤ 1) :
    Control 1 k x (cut (dq g o κ c θ) s-cut (defect g o κ c θ) s) (price k C*H) := by
  have hp := (exp_pair hf hh).1.mul (hl.q s x)
  rw [price,mul_assoc,mul_right_comm (expCost k)]
  apply hp.cong
  filter_upwards with y
  simp only [cut,dq,Pi.sub_apply,Pi.mul_apply,defect]
  ring

theorem Low.source_bound (hl : Low o κ c θ k C) (hf : Control 1 k x (cut (df g o κ θ) s) H)
    (hh : H ≤ 1) (hw : Control 1 k x (cut (dw g o κ θ) s) A)
    (hu : Control 1 k x (cut (du g o κ θ) s) A) :
    Control 1 k x (cut (source g o κ c θ) s) (work k C*A) := by
  have hp := (exp_pair hf hh).2.mul (((hl.z s x).mul hu).add (hw.mul (hl.q s x)))
  rw [show work k C*A = 2^k*((expCost k+1)*(2^k*(C*A)+2^k*(A*C))) by unfold work; ring]
  exact hp

theorem Low.small (hl : Low o κ c θ k C) :
    ∀ᶠ A : ℝ in atTop,
      budget k C*((1+(A-clock o κ o.a))*exp (-4*A)) ≤ exp (-3*A) := by
  have hc := hl.large
  have hx := expCost_pos k
  have hp : 0 ≤ budget k C := by unfold budget price work; positivity
  filter_upwards [Shadow.dominates one_pos 1 (2*budget k C),eventually_ge_atTop
    (1-clock o κ o.a)] with A ha hb
  rw [pow_one,one_mul] at ha
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    ((show budget k C*(1+(A-clock o κ o.a)) ≤ 2*budget k C*A by
      linarith only [mul_le_mul_of_nonneg_left hb hp]).trans ha.le)
    (exp_pos (-4*A)).le).trans
  rw [← exp_add,show A+-4*A = -3*A by ring]

end
end Tidal.Recover
