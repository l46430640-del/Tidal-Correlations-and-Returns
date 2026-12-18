import Tidal.Section.Roots

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

open Selection (z)

variable {c C σ α ν T : ℝ} {u : Base} {l : ℝ}

theorem energy (hc : 0 < c) (hC : 0 < C) {x : State} (h : Density c C x) :
    State.h x ≤ weight c C (x 0) / 4 * n x := by
  have ht := zero_lt_one.trans (one_lt_two.trans_le h.time)
  have hl := log_pos (one_lt_two.trans_le h.time)
  have hp := weight_pos hc hC h.time
  refine h.energy.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h.density (by positivity)))
  unfold weight low
  field_simp
  exact le_rfl

theorem Large.unit_budget (h : Large c C T) (hlog : log T^3 ≤ T) :
    weight c C T*Real.exp (-Xi T) ≤ 1 ∧ Real.exp (-T) ≤ Real.exp (-Xi T) := by
  have ht := zero_lt_one.trans (one_lt_two.trans_le h.time)
  have hl := log_pos (one_lt_two.trans_le h.time)
  have h1 : log T ≤ Xi T := by
    rw [Xi,le_div_iff₀ (by positivity)]
    linarith only [hlog]
  have h2 := (exp_le_exp.mpr h1)
  rw [exp_log ht] at h2
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine ⟨by linarith only [h.lapse,h2,ht],?_⟩
  rw [← exp_neg,exp_le_exp,neg_le_neg_iff]
  exact div_le_self ht.le (one_le_pow₀ (by linarith [h.logs]))

theorem Late.folded (h : Late c C α ν (u 0)) (hc : 0 < c) (hC : 0 < C)
    (hlog : log (u 0)^3 ≤ u 0) (hs : σ = 1 ∨ σ = -1) (hl : l ∈ sheet c C σ u) :
    |log (z u l)+σ*log (2*exp l/|u 1|)| ≤ 2*weight c C (u 0)*exp (-Xi (u 0)) := by
  let x := Selection.datum u l
  let P := weight c C (u 0)
  let R := exp (-Xi (u 0))
  have ht := h.grow _ le_rfl
  have hp : 0 < P := weight_pos hc hC ht.time
  have hr : 0 < R := exp_pos _
  obtain ⟨h1,h2⟩ := ht.unit_budget hlog
  have hm : State.h x ≤ P/4*n x := energy hc hC (initial hl.1)
  have hd : |root σ x/(2*n x)-1| ≤ P*R/4 := by
    have hn : 0 < n x := exp_pos _
    rw [div_sub_one (by positivity),abs_div,abs_of_pos (show 0 < 2*n x by positivity),
      div_le_iff₀ (by positivity)]
    exact (root_close hs hl).trans (by
      change 2*R*State.h x ≤ _
      linarith only [mul_le_mul_of_nonneg_left hm hr.le])
  have hb : 1 ≤ 2*(root σ x/(2*n x)) := by
    change P*R ≤ 1 at h1
    linarith [(abs_le.mp hd).1]
  have hv := log_diff two_pos hb (by norm_num : (1:ℝ) ≤ 2*1)
  rw [log_one,sub_zero,← expansion (abs_pos.mpr (show x 2 ≠ 0 from speed_ne hc hl.1)) rfl hs] at hv
  have hw : |log (r u l)+σ*log (2*exp l/|u 1|)| ≤ 2*(P*R/4) :=
    hv.trans (mul_le_mul_of_nonneg_left hd two_pos.le)
  obtain ⟨hz,ha⟩ := h.lower_bound hc hC hl.1
  have he := (log_diff hp hz ha).trans
    (mul_le_mul_of_nonneg_left ((h.law hc hl.1).2.2.trans h2) hp.le)
  have hu := abs_add_le (log (z u l)-log (r u l)) (log (r u l)+σ*log (2*exp l/|u 1|))
  rw [← add_assoc,sub_add_cancel] at hu
  change _ ≤ 2*P*R
  change _ ≤ P*R at he
  linarith only [hu,hw,he,mul_pos hp hr]

end
end Tidal.Section
