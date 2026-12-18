import Tidal.Scale.Branch
import Tidal.Pattern.Write

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y y' z : ℝ} {n b c : ℕ}

/-- The two perturbed bit records are identical. Even the lengths
coincide at every position except two places beyond the first split. -/
structure Blind (u : ℕ → Bool) (r : ℕ → ℕ) (v v' : ℕ → Bool)
    (s s' : ℕ → ℕ) (n : ℕ) : Prop where
  words : v = v'
  single : ∀ i, s i = s' i ↔ i ≠ n+2
  before : First (fun i => r i ≠ s i) n
  after : First (fun i => r i ≠ s' i) n
  bit : First (fun i => u i ≠ v i) (n+1)

theorem symbols (hy : Base y) (hz : z ∈ Ioo (0:ℝ) 1) (hb : 3 ≤ b)
    (he : gaussMap^[n] y = gaussWord [3,1,b] z) :
    digit y n = 3 ∧ digit y (n+1) = 1 ∧ digit y (n+2) = b ∧
    bits y n = true ∧ bits y (n+1) = false ∧ bits y (n+2) = true ∧
    gaussMap^[n+3] y = z := by
  obtain ⟨h₀,he⟩ := head (gaussWord_mem_open_unit [1,b] (by simp; omega) hz)
    (by decide : 1 ≤ 3) he
  obtain ⟨h₁,he⟩ := head (gaussWord_mem_open_unit [b] (by simp; omega) hz) (le_refl 1) he
  obtain ⟨h₂,hz'⟩ := head hz (show 1 ≤ b by omega) he
  refine ⟨h₀,h₁,h₂,Pattern.digit_true hy h₀.ge,?_,Pattern.digit_true hy (h₂ ▸ hb),hz'⟩
  rw [Echo.rule hy,h₁]; rfl

theorem blind (hx : Base x) (hy : Base y) (hy' : Base y') (hz : z ∈ Ioo (0:ℝ) 1)
    (hb : 3 ≤ b) (hc : 3 ≤ c) (hbc : b ≠ c)
    (hn : digit x n = 4) (ht : 3 ≤ digit x (n+1))
    (h : y = branch x n (gaussWord [3,1,b] z)) (h' : y' = branch x n (gaussWord [3,1,c] z)) :
    Blind (bits x) (digit x) (bits y) (bits y') (digit y) (digit y') n := by
  obtain ⟨ha,he⟩ := common_prefix hy.typical.1
    (gaussWord_mem_open_unit [3,1,b] (by simp; omega) hz) h
  obtain ⟨ha',he'⟩ := common_prefix hy'.typical.1
    (gaussWord_mem_open_unit [3,1,c] (by simp; omega) hz) h'
  obtain ⟨hy₀,hy₁,hy₂,hu₀,hu₁,hu₂,hz₁⟩ := symbols hy hz hb he
  obtain ⟨hv₀,hv₁,hv₂,hw₀,hw₁,hw₂,hz'⟩ := symbols hy' hz hc he'
  have hb₁ := Pattern.digit_true hx (by omega : 3 ≤ digit x n)
  have he₁ := Fan.prior hx hy ha (hb₁.trans hu₀.symm)
  have he₂ := Fan.prior hx hy' ha' (hb₁.trans hw₀.symm)
  have hd (i) := @Streak.matching x y i n hx.typical.1 hy.typical.1 ha
  have hd' (i) := @Streak.matching x y' i n hx.typical.1 hy'.typical.1 ha'
  have hf (i : ℕ) (hi : n+3 ≤ i) : gaussMap^[i] y = gaussMap^[i] y' := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply _ j _ y',hz₁,hz']
  refine ⟨?_,?_,⟨by omega,fun i hi => not_not.mpr (hd i hi)⟩,
    ⟨by omega,fun i hi => not_not.mpr (hd' i hi)⟩,
    ⟨by dsimp only; rw [hu₁,Pattern.digit_true hx ht]; decide,fun i hi => not_not.mpr (he₁ i (by omega))⟩⟩
  · funext i
    by_cases hi : i ≤ n
    · exact (he₁ i hi).symm.trans (he₂ i hi)
    by_cases hj : n+3 ≤ i
    · rw [bits,bits,hf i hj]
    rcases (show i = n+1 ∨ i = n+2 by omega) with rfl|rfl
    · rw [hu₁,hw₁]
    rw [hu₂,hw₂]
  intro i
  by_cases hi : i < n
  · exact iff_of_true ((hd i hi).symm.trans (hd' i hi)) (by omega)
  by_cases hj : n+3 ≤ i
  · exact iff_of_true (by rw [digit,digit,hf i hj]) (by omega)
  rcases (show i = n ∨ i = n+1 ∨ i = n+2 by omega) with rfl|rfl|rfl <;> omega

end
end Tidal.Scale
