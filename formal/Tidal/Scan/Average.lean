import Tidal.Scan.Experiment

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Scan

def tail {Z : Type} (m : ℕ) (u : ℕ → Z) := fun n => u (m+n)

def average (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, f i)/n

theorem shift (m : ℕ) {f : ℕ → ℝ} (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |average (tail m f) n - average f n| ≤ m/(n:ℝ) := by
  have hs (k : ℕ) : ∑ i ∈ Finset.range m, f (k+i) ∈ Icc (0:ℝ) m :=
    ⟨Finset.sum_nonneg fun _ _ => (hf _).1,
     (Finset.sum_le_sum fun _ _ => (hf _).2).trans_eq (by simp)⟩
  have h₁ := hs 0
  simp only [zero_add] at h₁
  have h₂ := hs n
  have he := Finset.sum_range_add f m n
  rw [add_comm m n,Finset.sum_range_add] at he
  rw [average,average,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold tail
  rw [abs_le]
  constructor <;> linarith only [he,h₁.1,h₁.2,h₂.1,h₂.2]

theorem mean {f : ℕ → ℝ} {p : ℝ} (m : ℕ) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1)
    (h : Tendsto (average f) atTop (𝓝 p)) :
    Tendsto (average (tail m f)) atTop (𝓝 p) := by
  have hh : Tendsto (fun n => average (tail m f) n - average f n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (shift m hf n))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simpa only [zero_add,sub_add_cancel] using hh.add h

theorem joint_tail {u v : ℕ → Bool} {p : ℝ} (m : ℕ) {i j : Bool} {a d : ℕ}
    (h : Tendsto (joint u v i j a d) atTop (𝓝 p)) :
    Tendsto (joint (tail m u) (tail m v) i j a d) atTop (𝓝 p) := by
  let f (k : ℕ) : ℝ := if u (k+a) = i ∧ v (k+d) = j then 1 else 0
  have h₀ : Tendsto (average f) atTop (𝓝 p) := by
    unfold joint at h
    unfold average
    simpa only [f,div_eq_inv_mul] using h
  have hf : ∀ k, f k ∈ Icc (0:ℝ) 1 := fun k => by unfold f; split <;> simp
  have hh := mean m hf h₀
  unfold average tail at hh
  unfold joint tail
  simpa only [f,add_assoc,div_eq_inv_mul] using hh

variable {u v : ℕ → Bool}

theorem fraction_tail {p : ℝ} (m : ℕ) (h : Tendsto (fraction u v) atTop (𝓝 p)) :
    Tendsto (fraction (tail m u) (tail m v)) atTop (𝓝 p) :=
  mean (f := fun k => if u k ≠ v k then 1 else 0) m (fun _ => by split <;> simp) h

theorem change (m n : ℕ) :
    |fraction (tail m u) (tail m v) n - fraction u v n| ≤ m/(n:ℝ) :=
  shift (f := fun k => if u k ≠ v k then 1 else 0) m (fun _ => by split <;> simp) n

end Scan

end
end Tidal.Letter
