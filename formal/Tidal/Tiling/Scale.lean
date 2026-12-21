import Tidal.Tiling.Mesh

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tiling
noncomputable section
open scoped NNReal

open Collar Real
variable {a b w P x y δ A r : ℝ} {N : ℕ}
open Bounds

def count (a b A : ℝ) := ⌈(b-a)/(2*exp (-A/2))⌉₊
def width (a b A : ℝ) := (b-a)/(2*count a b A)

theorem mesh (hab : a < b) (A : ℝ) : Mesh a b (width a b A) (count a b A) := by
  have hp : 0 < count a b A := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hab) (by positivity))
  refine ⟨hp,div_pos (sub_pos.mpr hab) (by positivity),?_⟩
  rw [width,mul_div_cancel₀ _ (by positivity)]

theorem upper (hab : a < b) (A : ℝ) : width a b A ≤ exp (-A/2) := by
  have hp := (mesh hab A).count
  unfold width
  rw [div_le_iff₀ (by positivity)]
  have hu : (b-a)/(2*exp (-A/2)) ≤ count a b A := Nat.le_ceil _
  linarith only [(div_le_iff₀ (by positivity : 0 < 2*exp (-A/2))).mp hu]

theorem lower (hab : a < b) : ∀ᶠ A : ℝ in atTop, exp (-A/2)/2 ≤ width a b A := by
  have ht : Tendsto (fun A : ℝ => exp (-A/2)) atTop (𝓝 0) := by
    simp only [neg_div]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const two_pos))
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos (sub_pos.mpr hab)))] with A hA
  have hp := (mesh hab A).count
  unfold width
  rw [le_div_iff₀ (by positivity)]
  have he : (count a b A:ℝ) < (b-a)/(2*exp (-A/2))+1 :=
    Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at he
  linarith

variable {α : Type*} {s : Scale α} {T : α → ℝ}
def travel (s : Scale α) (R : ℝ) (T : α → ℝ) (i : α) := s.size R i * exp (-T i)

theorem extra (h : Late s T) (R : ℝ) (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.l, 2*travel s R T i / width a b (T i) ≤ exp ((-1/2+ε)*T i) := by
  filter_upwards [h.top.eventually (lower hab),s.absorb 4 R,h.upper (R+1) hε]
    with i hi he ht
  rw [div_le_iff₀ (mesh hab _).width]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (exp_pos _).le)
  rw [← mul_div_assoc,← exp_add,show (-1/2+ε)*T i+-T i/2 = ε*T i + -T i by ring,exp_add]
  unfold travel
  linarith [mul_le_mul_of_nonneg_right (he.trans ht) (exp_pos (-T i)).le]

theorem safe (h : Late s T) (R : ℝ) (hab : a < b) (hδ : 0 < δ) :
    ∀ᶠ i in s.l, 2*travel s R T i ≤ δ*width a b (T i) := by
  have he := extra h R hab (by norm_num : (0:ℝ) < 1/4)
  have ht := tendsto_exp_atBot.comp
    (h.top.const_mul_atTop_of_neg (by norm_num : (-1/2+1/4:ℝ) < 0))
  exact (he.and (ht.eventually (ge_mem_nhds hδ))).mono fun i hi =>
    (div_le_iff₀ (mesh hab _).width).mp (hi.1.trans hi.2)

theorem floor_width (hab : a < b) :
    ∀ᶠ A : ℝ in atTop, exp (-A) ≤ width a b A := by
  have ht : Tendsto (fun A : ℝ => exp (-A/2)) atTop (𝓝 0) := by
    simp only [neg_div]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const two_pos))
  filter_upwards [lower hab,ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with A hA he
  refine le_trans ?_ hA
  rw [show exp (-A) = exp (-A/2) * exp (-A/2) by rw [← exp_add]; congr 1; ring]
  linarith [mul_le_mul_of_nonneg_left he (exp_pos (-A/2)).le]

end
end Tidal.Tiling
