import Tidal.Scale.Branch
import Tidal.Scale.Tails

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

/-- The first record rings j counts beyond the common prefix. -/
def Ring (r s : ℕ → ℕ) (ε : ℝ) (n j : ℕ) :=
  Echo.firstLength r s = n ∧ clock r ε = n+j

variable {x y u v ε : ℝ} {n : ℕ}

theorem early (h : Separation x y ε) (hx : digit x n = 8) (hy : digit y n = 1)
    (hu : gaussMap^[n] x < 1/8) (hv : v ∈ Ioo (0:ℝ) 1) (ht : 1/2 < v)
    (he : y = branch x n v) : Ring (digit x) (digit y) ε n 1 := by
  have ha := (common_prefix h.right hv he).1
  have hs := split_eq h.left h.right ha (by omega)
  have hQ : 8 * Q x n ≤ Q x (n+1) := by
    change _ ≤ (digits x n:ℝ)*Q x n + (gaussDenoms (digits x) n).2
    rw [h.left.nat_digit,hx]
    push_cast
    exact le_add_of_nonneg_right (gaussDenoms_bounds ..).2.1
  have h₁ := (coarse h.left (n := n) rfl hv he).2
  have h₂ := (neg_le_abs _).trans h₁
  have h₃ := (mul_le_mul_of_nonneg_right h.upper (sq_nonneg (Q x n)))
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by norm_num) (Q_pos ..).le) hQ 2) h.positive.le
  have h₅ : 1 ≤ ε * Q x (n+1)^2 := by linarith only [h₂,h₃,h₄,hu,ht]
  refine ⟨hs,show alarm x ε = n+1 from ?_⟩
  have hh := h.locate.1
  rw [hs] at hh
  exact le_antisymm (le_of_not_gt fun hi => (Streak.alarm_first x h.positive).2 _ hi h₅) hh

theorem quick {A σ l δ : ℝ} {E H : Set ℝ} {f : ℝ → ℝ}
    (h : Supply A σ l E H f) (hh : Streak.side σ n = 1)
    (hx : gaussMap^[n] (f l) ∈ gaussCylinder [8])
    (hr : Available f l σ δ H n {[1]}) :
    ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧ Ring (digit (f l)) (digit (f (l+ε))) ε n 1 := by
  obtain ⟨z,hz,hz'⟩ := hx
  obtain ⟨w,hw,hi⟩ := hr
  have hu : gaussMap^[n] (f l) < 1/8 := by
    rw [← hz']
    change gaussInv (8:ℕ) z < _
    rw [gaussInv]
    exact one_div_lt_one_div_of_lt (by norm_num) (by push_cast; linarith [hz.1])
  have hv : 1/2 < gaussWord [1] w := by
    change _ < gaussInv (1:ℕ) w
    rw [gaussInv]
    refine one_div_lt_one_div_of_lt ?_ ?_ <;> push_cast <;> linarith [hw.1,hw.2]
  have ht := gaussWord_mem_open_unit [1] (by simp) hw
  obtain ⟨ε,hε,he,hv'⟩ := hi [1] (by simp) (by rw [hh]; linarith only [hu,hv])
  have hs := supply_gap h hε he.1
  refine ⟨ε,hε,he,early hs (head hz (by decide : 1 ≤ 8) hz'.symm).1 ?_ hu ht hv hv'⟩
  exact (head hw (by decide : 1 ≤ 1) (common_prefix hs.right ht hv').2).1

end
end Tidal.Scale
