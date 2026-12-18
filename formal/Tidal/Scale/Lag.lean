import Tidal.Fresh.Letters
import Tidal.Fresh.Transfer

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped ENNReal Classical

variable {A σ l r : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

/-- The stopping depth may select a different measurable tail test
at every cylinder size. -/
theorem Calibrated.test (h : Calibrated A σ S f) (ha : error A ≤ 1/32)
    (hm : MeasurableSet S) (hf : Measurable f) (hl : l ∈ S) (hr : 0 < r)
    {V : ℕ → Set ℝ} (hv : ∀ n, MeasurableSet (V n)) {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ n, phase (V n) ≤ ENNReal.ofReal b) :
    volume (Ioo 0 r ∩ Fresh.fails S f l V) ≤ ENNReal.ofReal (19/2*b*r) := by
  have hfib : Fiber S f (32/93) := by
    refine ⟨hm,hf.aemeasurable,fun _ hx => (h.2.2 _ hx).1,by norm_num,fun x hx y hy => ?_⟩
    rw [abs_sub_comm x y]
    linarith only [(h.gap ha hx hy).1]
  have hn (ε : ℝ) (he : 0 < ε) (hy : l+ε ∈ S) :
      Streak.Near (33/8) (f l) (f (l+ε)) ε := by
    obtain ⟨h₁,h₂⟩ := h.gap ha hl hy
    rw [add_sub_cancel_left,abs_of_pos he] at h₁ h₂
    exact ⟨by norm_num,hfib.image _ hl,hfib.image _ hy,he,by linarith,h₂⟩
  refine (Fresh.volume_bound hfib hn hv (fun w => ht w.val.1) hb).trans ?_
  apply ENNReal.ofReal_le_ofReal
  linarith only [show 0 ≤ b*r by positivity]

/-- The target word may be chosen independently for each stopping
depth, using the entire record of the first observer. -/
theorem Calibrated.hits (h : Calibrated A σ S f) (ha : error A ≤ 1/32)
    (hm : MeasurableSet S) (hf : Measurable f) (hl : l ∈ S) (hr : 0 < r)
    (u : ℕ → ℕ → Bool) (k : ℕ) :
    volume (Ioo 0 r ∩ Fresh.fails S f l (fun n => Fresh.spell (u n) k)) ≤
      ENNReal.ofReal (19*(13/20:ℝ)^k*r) := by
  refine (h.test ha hm hf hl hr (fun n => Fresh.measurable_spell (u n) k)
    (by positivity : 0 ≤ 2*(13/20:ℝ)^k) (fun n => Fresh.spell_length (u n) k)).trans_eq ?_
  congr 1
  ring

/-- After the lengths have split, a long wait for the bits to split
is exponentially rare in *every* interval of positive perturbations at zero. -/
theorem Calibrated.late_bits (h : Calibrated A σ S f) (ha : error A ≤ 1/32)
    (hm : MeasurableSet S) (hf : Measurable f) (hl : l ∈ S) (hr : 0 < r) (k : ℕ) :
    volume (Ioo 0 r ∩ {ε | l+ε ∈ S ∧
      Bits (f l) (f (l+ε)) (Echo.splitAt (f l) (f (l+ε))+3+k)}) ≤
    ENNReal.ofReal (19*(13/20:ℝ)^k*r) := by
  let u (n i : ℕ) := Subsequence.letter (f l) (n+3+i)
  refine (measure_mono ?_).trans (h.hits ha hm hf hl hr u k)
  rintro ε ⟨he,hy,hh⟩
  refine ⟨he,hy,?_⟩
  intro n i hi
  rw [← Subsequence.letter_tail]
  exact (hh _ (Nat.add_lt_add_left hi (n+3))).symm

end
end Tidal.Scale
