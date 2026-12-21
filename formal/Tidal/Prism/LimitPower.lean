import Tidal.Prism.SmallTrace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}


open Optics Precision
open scoped Matrix
variable {M N : Mat} {H β : ℝ}


def size (s : Side) (x : ℝ) := √(4*gap s x*(1+gap s x))

theorem size_bounds (hx : 1 < x) (s : Side) :
    0 < size s x ∧ size s x ≤ 5 ∧ 4*gap s x ≤ size s x^2 := by
  have hh := gap_pos hx s
  have hu : gap s x ≤ 2 := by
    have hp := zero_lt_one.trans hx
    have hb := (one_div_lt_one_div_of_lt one_pos hx)
    rw [div_one] at hb
    cases s <;> simp only [gap,Side.sign] <;> linarith [one_div_pos.mpr hp]
  refine ⟨by unfold size; positivity,?_,?_⟩
  · rw [size,sqrt_le_iff]
    constructor <;> nlinarith
  rw [size,sq_sqrt (by positivity)]
  nlinarith

def model (s : Side) (x c b : ℝ) :=
  back (c:ℂ) b (arc (major x) (1/x:ℝ) ↑(s.sign:ℝ))

theorem real_weight (s : Side) (x c b : ℝ) :
    Optics.weight (model s x c b) = √(invariant (model s x c b)).re := by
  have hs : (model s x c b)ᵀ = model s x c b := by
    simp only [model,back,Matrix.transpose_mul,Matrix.diagonal_transpose,
      Matrix.transpose_transpose,Matrix.mul_assoc]
  have hm : Optics.magnetic (model s x c b) = 0 := by
    simp only [Optics.magnetic,model,real_back]
    simp
  have he := Gauge.difference (model s x c b)
  rw [hs,← sq,hm,sub_zero] at he
  rw [Optics.weight,← Gauge.sum,hm,add_zero,he]
  rfl

theorem limit_power (hx : 1 < x) (s : Side) (hu : c^2+b^2 = 1) :
    Optics.weight (model s x c b) = size s x ∧
    invariant (model s x c b) = ((size s x^2:ℝ):ℂ) ∧
    ‖Matrix.trace (model s x c b ^ 3)‖ ≤ size s x^4 := by
  obtain ⟨hq,hc⟩ := invariants hu hx s
  have hp := zero_lt_one.trans hx
  have hg := gap_pos hx s
  have hq' : invariant (model s x c b) = ((4*gap s x*(1+gap s x):ℝ):ℂ) := hq
  rw [real_weight,hq',Complex.ofReal_re,size,sq_sqrt (by positivity)]
  refine ⟨rfl,rfl,?_⟩
  rw [model,hc,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by
    change -12*(1/x)*gap s x^2 < 0
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
      (by positivity)),show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt (by positivity)]
  change -(-12*(1/x)*gap s x^2) ≤ _
  calc
    _ = 12*(1/x)*gap s x^2 := by ring
    _ ≤ 12*1*gap s x^2 := by gcongr; exact (div_lt_one hp).mpr hx |>.le
    _ ≤ (4*gap s x)^2 := by nlinarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith)) 2

end
end Tidal.Prism
