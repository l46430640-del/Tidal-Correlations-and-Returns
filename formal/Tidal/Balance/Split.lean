import Tidal.Balance.Cap

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (threshold)

variable {S H L : Set ℝ} {h r E : ℝ}

set_option maxHeartbeats 900000 in
private theorem both (hh : 2 ≤ h) :
    (h+0.5)*(squares (h+0.707)*0.66 + squares (h+0.414)*0.194) ≤ 1 := by
  apply le_trans (b := (h+0.5)*(approx 4 (h+0.707)*0.66+approx 4 (h+0.414)*0.194))
  · gcongr <;> apply (bounds _).2 <;> linarith
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le hh
  unfold approx
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
private theorem last (hh : 2.707 ≤ h) :
    h*(squares h*0.66 + squares (h+0.414)*0.194) ≤ 1 := by
  apply le_trans (b := h*(approx 4 h*0.66+approx 4 (h+0.414)*0.194))
  · gcongr <;> apply (bounds _).2 <;> linarith
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le hh
  unfold approx
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

private theorem cap_part {R : Set ℝ} {a b : ℝ} (hh : 2 ≤ h) (hb : 1 ≤ b)
    (hs : Shape R) (ha : 0 ≤ a)
    (ht : ∀ t ∈ arc b R, (r ≤ t → a ≤ t) ∧ a ≤ 1+t) :
    phase.real (cap h r (arc b R)) ≤ squares (h+a)*load (row b) R := by
  have hm := arc_meas b hs.meas
  rw [← arc_size hb hs.meas]
  exact (cap_size (by linarith) r hm).trans (charge_above hh hm (by linarith) ht)

theorem cap_pair (hh : 2 ≤ h) (hr : r ∈ Icc (0:ℝ) 1) (he : 0 < E)
    (ha : Shape H) (hb : Shape L)
    (ea : load (row 1) H ≤ 0.66*E) (eb : load (row 2) L ≤ 0.194*E) :
    (h+r)*phase.real (cap h r (arc 1 H ∪ arc 2 L)) ≤ E := by
  have hu := (measureReal_mono (μ := phase) (cap_union h r (arc 1 H) (arc 2 L))).trans
    (measureReal_union_le _ _)
  by_cases ht : r ≤ 0.5
  · have h₁ := cap_part (r := r) hh le_rfl ha (by norm_num : (0:ℝ) ≤ 0.707)
      (fun _ hx => ⟨fun _ => ha.high hx,by linarith [ha.high hx]⟩)
    have h₂ := cap_part (r := r) hh (by norm_num : (1:ℝ) ≤ 2) hb
      (by norm_num : (0:ℝ) ≤ 0.414) (fun _ hx =>
        ⟨fun _ => by linarith [(hb.low hx).1,threshold.1.1],
          by linarith [(hb.low hx).1,threshold.1.1]⟩)
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left ea (squares_pos (by linarith)).le)
    have h₄ := h₂.trans (mul_le_mul_of_nonneg_left eb (squares_pos (by linarith)).le)
    refine le_trans (mul_le_mul (by linarith : h+r ≤ h+0.5) (hu.trans (add_le_add h₃ h₄))
      measureReal_nonneg (by linarith)) ?_
    linarith only [mul_le_mul_of_nonneg_right (both hh) he.le]
  let a := max r 0.707
  have hl : r ≤ a := le_max_left ..
  have ho : 0.707 ≤ a := le_max_right ..
  have hk : a ≤ 1 := max_le hr.2 (by norm_num)
  have h₁ := cap_part (r := r) hh le_rfl ha (by linarith : 0 ≤ a)
    (fun _ hx => ⟨fun hx' => max_le hx' (ha.high hx),by linarith [ha.high hx]⟩)
  have h₂ := cap_part (r := r) hh (by norm_num : (1:ℝ) ≤ 2) hb
    (by linarith : 0 ≤ a+0.414) (fun _ hx =>
      ⟨fun _ => by linarith [(hb.low hx).2],by linarith [(hb.low hx).1,threshold.1.1]⟩)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left ea (squares_pos (by linarith)).le)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left eb (squares_pos (by linarith)).le)
  refine le_trans (mul_le_mul (by linarith : h+r ≤ h+a) (hu.trans (add_le_add h₃ h₄))
    measureReal_nonneg (by linarith)) ?_
  rw [← add_assoc h a]
  linarith only [mul_le_mul_of_nonneg_right (last (by linarith : 2.707 ≤ h+a)) he.le]

theorem cap_small (hh : 2 ≤ h) (hr : r ∈ Icc (0:ℝ) 1) (he : 0 < E)
    (hm : MeasurableSet S) (ht : S ⊆ Icc (0.5:ℝ) 0.708) (hs : phase.real S ≤ 0.43*E) :
    (h+r)*phase.real (cap h r S) ≤ E := by
  have hi : 2 ≤ h+r := by linarith [hr.1]
  have hu := (cap_size (by linarith) r hm).trans (charge_above hh hm (a := r) (by linarith)
    (fun _ hx => ⟨id,by linarith [(ht hx).1,hr.2]⟩))
  have : 0 < h+r-0.5 := by linarith
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul (coarse hi).2 hs
    measureReal_nonneg (by positivity))) (by linarith)).trans ?_
  field_simp
  linarith

end
end Tidal.Balance
