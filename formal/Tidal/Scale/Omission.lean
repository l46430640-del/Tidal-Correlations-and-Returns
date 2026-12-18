import Tidal.Scale.Borders
import Tidal.Scale.Blind
import Tidal.Scale.Tails

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y y' z t ε η M : ℝ} {n b : ℕ}

theorem factor (h : Separation x y ε) (h' : Separation x y' η)
    (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1) (hb : 3 ≤ b)
    (hM : 0 < M) (hB : 3200*M < b)
    (hx : gaussMap^[n] x = gaussWord [4,b,4] t)
    (hy : y = branch x n (gaussWord [3,1,b] z))
    (hy' : y' = branch x n (gaussWord [3,1,3] z)) : M*ε < η := by
  have hl := from_left ht hb
  have hr := from_right hz hb
  have hc := (coarse h.left hx (gaussWord_mem_open_unit [3,1,b] (by simp; omega) hz) hy).1
  have hd := (coarse h.left hx (gaussWord_mem_open_unit [3,1,3] (by simp) hz) hy').2
  have hu := mul_le_mul_of_nonneg_right h.lower (sq_nonneg (Q x n))
  have hv := mul_le_mul_of_nonneg_right h'.upper (sq_nonneg (Q x n))
  rw [abs_of_neg (sub_neg.mpr (hl.2.trans hr.1))] at hc
  have h₁ : ε * Q x n^2 < 4/3 * (1/b) := by
    linarith only [hl.1,hr.2,hc,hu]
  have h₂ : 1/2400 < η * Q x n^2 := by
    linarith only [hl.2,farther hz,(neg_le_abs _).trans hd,hv]
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have h₃ : M*(4/3 * (1/b)) < 1/2400 := by
    rw [mul_one_div,← mul_div_assoc,div_lt_iff₀ hp]
    linarith
  have h₄ := (mul_lt_mul_of_pos_left h₁ hM).trans (h₃.trans h₂)
  rw [← mul_assoc] at h₄
  exact lt_of_mul_lt_mul_right h₄ (sq_nonneg _)

def Ambiguous (H : Set ℝ) (u : ℕ → Bool) (r : ℕ → ℕ)
    (V : ℝ → ℕ → Bool) (T : ℝ → ℕ → ℕ) (δ M : ℝ) (n : ℕ) :=
  ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧ ∃ η ∈ H, η ∈ Ioo 0 δ ∧ M*ε < η ∧
    Blind u r (V ε) (V η) (T ε) (T η) n

theorem ambiguous {A σ l δ : ℝ} {E H : Set ℝ} {f : ℝ → ℝ}
    (h : Supply A σ l E H f) (hx : Base (f l)) (hy : ∀ ε ∈ H, Base (f (l+ε)))
    (hb : 3 < b) (hM : 0 < M) (hB : 3200*M < b)
    (hh : Streak.side σ n = 1)
    (ht : gaussMap^[n] (f l) ∈ gaussCylinder [4,b,4])
    (hr : Available f l σ δ H n {[3,1,b],[3,1,3]}) :
    Ambiguous H (bits (f l)) (digit (f l)) (fun ε => bits (f (l+ε)))
      (fun ε => digit (f (l+ε))) δ M n := by
  obtain ⟨t,ht,hx'⟩ := ht
  obtain ⟨z,hz,hz'⟩ := hr
  have hu := (from_left ht hb.le).2
  obtain ⟨ε,hε,hp,he⟩ := hz' [3,1,b] (by simp) (by
    rw [hh,← hx',one_mul,sub_pos]; exact hu.trans (from_right hz hb.le).1)
  obtain ⟨η,hη,hq,he'⟩ := hz' [3,1,3] (by simp) (by
    rw [hh,← hx',one_mul,sub_pos]; exact hu.trans (from_right hz le_rfl).1)
  have hc := factor (supply_gap h hε hp.1) (supply_gap h hη hq.1)
    ht hz hb.le hM hB hx'.symm he he'
  obtain ⟨ha,hd⟩ := head (gaussWord_mem_open_unit [b,4] (by simp; omega) ht)
    (by decide : 1 ≤ 4) hx'.symm
  have h₁ := (head (gaussWord_mem_open_unit [4] (by simp) ht)
    (show 1 ≤ b by omega) hd).1
  exact ⟨ε,hε,hp,η,hη,hq,hc,blind hx (hy _ hε) (hy _ hη) hz hb.le le_rfl hb.ne'
    ha (by omega) he he'⟩

end
end Tidal.Scale
