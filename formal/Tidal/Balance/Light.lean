import Tidal.Balance.Maximum

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (threshold peak_pos)
open Warning (error)

variable {v : ℕ → Bool} {f : ℝ → ℝ} {n j : ℕ} {e : ℝ}

theorem peak_step (j : ℕ) : peak (j+1) ≤ 0.4143*peak j :=
  (Spelling.next_peak j).1.trans (mul_le_mul_of_nonneg_right
    (by linarith [threshold.1.2]) (peak_pos _).le)

theorem price_step (hj : 0 < j) : Warning.error (j+1) < Warning.error j := by
  linarith only [(price_range hj).1,(price_range (show 0 < j+1 by omega)).2,peak_step j,peak_pos j]

theorem light (hv : v n = true) (hj : tally v (n+1) = j) (a b : Bool) :
    phase.real (loss flat v (n+1) a b) ≤ 0.555*peak j := by
  rw [← load_flat,equalize flat_past hv]
  apply (value_range flat_past hv).2.trans
  rw [load_flat]
  exact mul_le_mul_of_nonneg_left (Spelling.below hj) (by norm_num)

theorem entry_light (h₀ : v 0 = true) (hv : v n = true) (hj : tally v (n+1) = j)
    (a b : Bool) (d : ℕ) :
    load (row (d+1)) (loss (row (d+1)) v (n+1) a b) ≤
      0.555*(41/40/(((d:ℝ)+1)*(d+1+median))*peak j) := by
  have hh : 1 ≤ (d:ℝ)+1 := by simp
  have hf := row_past hh
  have hs : 0 < j := hj ▸ last_pos hv
  rw [equalize hf hv]
  apply (value_range hf hv).2.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 0.555)
  rw [← arc_size hh (Fresh.measurable_spell ..)]
  have hd : arc (d+1) (spell v (n+1)) ⊆ branch d '' (Spelling.target v j ∩ J) := by
    obtain ⟨hm,ht,_⟩ := Spelling.stopped hj.ge
    rw [Spelling.target,if_pos ht]
    exact image_mono (fun _ h => ⟨fun i hi => h.1 i (hi.trans_le hm),h.2⟩)
  have hp := peak_pos j
  have := Fluctuation.mark.1
  exact (measureReal_mono hd).trans (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (Spelling.prepend_one hs h₀ d))

theorem row_light (h₀ : v 0 = true) (hv : v n = true) (hj : tally v (n+1) = j)
    (a b : Bool) :
    load (row 1) (loss (row 1) v (n+1) a b) ≤ 0.405*peak j ∧
    load (row 2) (loss (row 2) v (n+1) a b) ≤ 0.119*peak j := by
  have h₁ := entry_light h₀ hv hj a b 0
  have h₂ := entry_light h₀ hv hj a b 1
  norm_num at h₁ h₂
  have := Fluctuation.mark.1
  have hp := peak_pos j
  constructor
  · refine h₁.trans ?_
    field_simp
    linarith [threshold.1.1]
  refine h₂.trans ?_
  field_simp
  linarith [threshold.1.1]

end
end Tidal.Balance
