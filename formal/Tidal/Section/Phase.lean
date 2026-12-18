import Tidal.Section.Small

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! The logarithmic phase is an asymptotic isometry, with an
orientation determined by the side of the energy minimum. -/

open Selection (z)

variable {c C α ν σ : ℝ} {u : Base} {l m : ℝ}
  (h : Late c C α ν (u 0)) (hc : 0 < c) (hC : 0 < C)
include h hc hC

theorem Late.lower_bound (hl : l ∈ E c C u) :
    1 ≤ weight c C (u 0)*z u l ∧ 1 ≤ weight c C (u 0)*r u l := by
  have ht := h.grow _ le_rfl
  have hp := weight_pos hc hC ht.time
  have he := separated hc hC hl
  have hu := (abs_le.mp (h.law hc hl).2.2).1
  constructor
  · linarith only [he,(ht.budget hc hC).1,mul_le_mul_of_nonneg_left hu hp.le]
  · linarith

theorem Late.isometry (hs : σ = 1 ∨ σ = -1) (hl : l ∈ sheet c C σ u)
    (hm : m ∈ sheet c C σ u) :
    |log (z u m)-log (z u l)+σ*(m-l)| ≤ 3*exp (-Xi (u 0))*|m-l| := by
  have ht := h.grow _ le_rfl
  have hp := weight_pos hc hC ht.time
  have hu := speed_ne hc hl.1
  have he := log_secant hu (slope_near hs hl) (slope_near hs hm)
  obtain ⟨hx,ha⟩ := h.lower_bound hc hC hm.1
  obtain ⟨hy,hb⟩ := h.lower_bound hc hC hl.1
  have hd := h.lip hc hl.1 hm.1
  have hv := hd.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (neg_le_neg (le_mul_of_one_le_left (by linarith [ht.time]) h.lower))) (abs_nonneg _))
  have hf := (ratio hp hx hy ha hb (r_mem hu _).2.le (exp_pos _).le (secant hu l m)
    (h.law hc hl.1).2.2 hv).trans (mul_le_mul_of_nonneg_right (ht.budget hc hC).2 (abs_nonneg _))
  have hg := abs_add_le ((log (z u m)-log (z u l))-(log (r u m)-log (r u l)))
    (log (r u m)-log (r u l)+σ*(m-l))
  rw [← add_assoc,sub_add_cancel] at hg
  linarith only [hg,hf,he]

theorem Late.inverse (hs : σ = 1 ∨ σ = -1) (hl : l ∈ sheet c C σ u)
    (hm : m ∈ sheet c C σ u) :
    |m-l| ≤ 2*weight c C (u 0)*|z u m-z u l| :=
  invert hs (weight_pos hc hC (h.grow _ le_rfl).time)
    (h.lower_bound hc hC hm.1).1 (h.lower_bound hc hC hl.1).1
    (h.grow _ le_rfl).tiny (h.isometry hc hC hs hl hm)

end
end Tidal.Section
