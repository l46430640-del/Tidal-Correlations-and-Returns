import Tidal.Scale.Branch

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y y' z t u : ℝ} {n b : ℕ}

theorem last_digit (hz : z ∈ Ioo (0:ℝ) 1) (hb : 3 ≤ b) :
    gaussWord [b] z ∈ Ioo (0:ℝ) (1/b) := by
  refine ⟨(gaussWord_mem_open_unit [b] (by simp; omega) hz).1,?_⟩
  simp only [gaussWord,gaussInv]
  exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) (by linarith [hz.1])

theorem from_left (hz : z ∈ Ioo (0:ℝ) 1) (hb : 3 ≤ b) :
    gaussWord [4,b,4] z ∈ Ioo (1/4-1/(b:ℝ)) (1/4) := by
  let a := gaussWord [b,4] z
  have ha : a ∈ Ioo (0:ℝ) (1/b) := last_digit (gaussWord_mem_open_unit [4] (by simp) hz) hb
  have hp := ha.1
  have hr : gaussWord [4,b,4] z = 1/(4+a) := by
    change gaussInv (4:ℕ) a = _
    rw [gaussInv,Nat.cast_ofNat]
  rw [hr]
  refine ⟨lt_trans (by linarith [ha.2] : 1/4-1/(b:ℝ) < 1/4-a) ?_,
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem close_form (ht : 0 < t) :
    gaussWord [3,1] t = 1/4+t/(16+12*t) := by
  simp only [gaussWord,gaussInv,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

theorem from_right (hz : z ∈ Ioo (0:ℝ) 1) (hb : 3 ≤ b) :
    gaussWord [3,1,b] z ∈ Ioo (1/4:ℝ) (1/4+1/(b:ℝ)) := by
  let a := gaussWord [b] z
  have ha := last_digit hz hb
  have hp : 0 < a := ha.1
  change gaussWord [3,1] a ∈ _
  rw [close_form hp]
  exact ⟨lt_add_of_pos_right _ (by positivity),add_lt_add_right
    ((div_le_self hp.le (by linarith : 1 ≤ 16+12*a)).trans_lt ha.2) _⟩

theorem farther (hz : z ∈ Ioo (0:ℝ) 1) :
    1/4+1/100 < gaussWord [3,1,3] z := by
  let a := gaussWord [3] z
  have ha : 1/4 < a := by
    unfold a
    simp only [gaussWord,gaussInv,Nat.cast_ofNat]
    refine one_div_lt_one_div_of_lt ?_ ?_ <;> linarith [hz.1,hz.2]
  have hp : 0 < a := by linarith
  change _ < gaussWord [3,1] a
  rw [close_form hp,add_lt_add_iff_left,lt_div_iff₀ (by positivity)]
  linarith

end
end Tidal.Scale
