import Tidal.Grid.History
import Tidal.Streak.Scale
import Tidal.Rival.Density

open Set Filter Topology Real
namespace Tidal.Rival
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Watch (time)
open Streak (edge level)

variable {x y z r ε b P : ℝ} {i a : ℕ}

theorem width_eq (x : ℝ) (i : ℕ) : width x i = exp (-time x (i+1)) := by
  rw [width,time,exp_neg,two_mul,exp_add,exp_log (Q_pos ..),sq,one_div]

/-- Almost every anchor has arbitrarily late jumps missing all
rounding boundaries simultaneously. Every base in the same cylinder
and every step in the specified interval use those same cells. -/
theorem gaps (hr : r ∈ Ioo (0:ℝ) (1/4096)) {R : ℕ} (hR : 1 < R) (b : ℝ) :
    ∀ᵐ x ∂phase, ∃ᶠ i in atTop, 16 ≤ jump x i ∧
      ∀ ε ∈ Ioo (r*width x i/2) (r*width x i), 1 < m ε ∧
      ∀ y, Point y → Agree (i+1) x y →
        Grid.Protected R (2*level 1 ε+b) ε y i := by
  let C := max 0 (b+4*log (Entropy.h+4))
  filter_upwards [typical_ae,Grid.jumps,Grid.clear hR (show 0 ≤ C from le_max_left ..)]
    with x hx hj hclear
  have ht := (tendsto_log_atTop.comp (Resolution.denom_top x)).const_mul_atTop two_pos
  have hu := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4))
  have hw := (tendsto_add_atTop_nat 1).eventually
    ((ht.eventually (eventually_gt_atTop 1)).and
      ((hx.lyapunov.eventually_le_const (lt_add_one Entropy.h)).and
        (hu.eventually (eventually_gt_atTop (log 2-log r)))))
  refine ((hj.and_eventually (hw.and (hclear.and
    (Grid.large.eventually (eventually_ge_atTop 16))))).mono ?_)
  rintro i ⟨hi,⟨h₁,h₂,h₃⟩,hu,hv⟩
  change 1 < time x (i+1) at h₁
  change log 2-log r < log (Resolution.count (i+1)) at h₃
  have hp := log_pos (Resolution.log_count (i+1))
  have hj : 1/Grid.thin i < jump x i := by
    rw [jump,lt_div_iff₀ (Q_pos ..)]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hi (Q_pos ..))
    change _ ≤ (digits x i:ℝ)*Q x i+(gaussDenoms (digits x) i).2
    rw [hx.1.nat_digit]
    exact le_add_of_nonneg_right (gaussDenoms_bounds ..).2.1
  have ht' : gaussMap^[i] x < Grid.thin i := by
    have he := (div_lt_div_iff₀ (Grid.thin_mem i).1 (hx.1.iter i).1.1).mp
      (hi.trans_le (Nat.floor_le (one_div_pos.mpr (hx.1.iter i).1.1).le))
    simpa using he
  have hs : 16 ≤ 1/Grid.thin i := by
    rw [Grid.thin,one_div,inv_div,le_div_iff₀ (Grid.rate_mem i).1]
    exact (mul_le_of_le_one_right (by norm_num) (Grid.rate_mem i).2).trans hv
  refine ⟨hs.trans hj.le,?_⟩
  intro ε he
  rw [width_eq] at he
  have h₄ := mul_pos hr.1 (exp_pos (-time x (i+1)))
  have h₅ := ((half_pos h₄).trans he.1)
  have h₆ := log_lt_log h₅ (he.2.trans_le (mul_le_of_le_one_left
    (exp_pos _).le (show r ≤ 1 by linarith [hr.2])))
  have h₇ := log_lt_log (half_pos h₄) he.1
  rw [log_exp] at h₆
  rw [log_div h₄.ne' two_ne_zero,log_mul hr.1.ne' (exp_pos _).ne',log_exp] at h₇
  have hm : 1 < m ε := by unfold m; linarith only [h₁,h₆]
  have h₈ := hpos
  have hb : time x (i+1) ≤ (Entropy.h+1)*size (i+1) :=
    ((div_le_iff₀ (by positivity : 0 < ((i+1:ℕ):ℝ))).mp h₂).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right two_pos.le) (by positivity))
  have hh := Streak.level_bound (by positivity) hb hm
    (by unfold m edge; linarith only [h₃,h₇,hp])
  rw [show Entropy.h+1+3 = Entropy.h+4 by ring] at hh
  refine ⟨hm,fun y hy he => (hu ht' _ ?_).protect hx.1 hj
    (by unfold m; linarith only [h₆]) hy he⟩
  have hg : -log (Grid.rate i) = edge 1 (i+1) := by
    simpa [Grid.rate] using Streak.edge_eq 1 (i+1)
  unfold Grid.ceiling
  linarith only [hg,hh,show b+4*log (Entropy.h+4) ≤ C from le_max_right ..]

end
end Tidal.Rival
