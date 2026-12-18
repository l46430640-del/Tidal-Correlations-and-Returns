import Tidal.Streak.Scale

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open Watch (time)
open Streak (edge level)
open Resolution (gauge)

def Jumps (x : ℝ) := ∀ b : ℝ, ∃ᶠ i in atTop,
  time x i+2*edge 1 (i+1)+b < time x (i+1)

/-- The critical series diverges even with an arbitrary constant in
the logarithmic correction. -/
theorem jumps : ∀ᵐ x ∂phase, Jumps x := by
  let r := fun n => gauge 2 (n+1)
  have hr : Resolution.Scale r := fun i => Resolution.gauge_scale two_pos _
  have hd : ¬Summable r := fun h =>
    lt_irrefl _ ((Resolution.gauge_sum two_pos).mp ((summable_nat_add_iff 1).mp h))
  have ha (j : ℕ) := Resolution.exceed hr hd (exp_pos j)
  filter_upwards [point_ae,ae_all_iff.mpr ha] with x hx he b
  obtain ⟨j,hj⟩ := exists_nat_gt b
  refine (he j).mono fun i hi => ?_
  have hu : 0 < exp j/r i := div_pos (exp_pos _) (hr _).1
  have hv : (digit x i:ℝ)*Q x i ≤ Q x (i+1) := by
    change _ ≤ (digits x i:ℝ)*Q x i + (gaussDenoms (digits x) i).2
    rw [hx.nat_digit]
    exact le_add_of_nonneg_right (gaussDenoms_bounds ..).2.1
  have hq := Q_pos x i
  have hw := log_lt_log (mul_pos hu hq) ((mul_lt_mul_of_pos_right hi hq).trans_le hv)
  have hi' : -log (r i) = edge 1 (i+1) := by
    simpa [r] using Streak.edge_eq 1 (i+1)
  rw [log_mul hu.ne' hq.ne',log_div (exp_pos _).ne' (hr _).1.ne',log_exp] at hw
  unfold time
  linarith only [hw,hj,hi',Nat.cast_nonneg (α := ℝ) j]

variable {x : ℝ}

-- Pick a step just larger than a cylinder at the end of a large
-- clock jump. Its beginning may be arbitrarily far below m.
theorem Jumps.intervals (h : Jumps x) (hx : Typical x) {L : ℝ} (hL : 0 ≤ L)
    (b : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ i : ℕ, ∃ r ∈ Ioo (0:ℝ) δ, ∀ ε ∈ Ioo (r/2) r,
      1 < m ε ∧ m ε+L < time x (i+1) ∧
        time x i+2*level 1 ε+b ≤ m ε := by
  have h₀ := hpos
  have ht := (tendsto_log_atTop.comp (Resolution.denom_top x)).const_mul_atTop two_pos
  obtain ⟨i,hi,h₁,h₂,h₃⟩ := ((h (b+L+2+4*log (Entropy.h+4))).and_eventually
    ((tendsto_add_atTop_nat 1).eventually
      ((ht.eventually (eventually_gt_atTop (L+3))).and
       ((ht.eventually (eventually_gt_atTop (L+2-log δ))).and
       (hx.lyapunov.eventually_le_const (lt_add_one Entropy.h)))))).exists
  change L+3 < time x (i+1) at h₁
  change L+2-log δ < time x (i+1) at h₂
  let r := exp (L+2-time x (i+1))
  refine ⟨i,r,⟨exp_pos _,(lt_log_iff_exp_lt hδ).mp (by linarith only [h₂])⟩,
    fun ε hε => ?_⟩
  have hr := exp_pos (L+2-time x (i+1))
  have he := log_lt_log ((half_pos hr).trans hε.1) hε.2
  have hh := log_lt_log (half_pos hr) hε.1
  dsimp only [r] at he hh
  rw [log_exp] at he
  rw [log_div hr.ne' two_ne_zero,log_exp] at hh
  have hm : 1 < m ε := by unfold m; linarith
  have hm' : m ε+L < time x (i+1) := by unfold m; linarith [Entropy.log_bounds.2]
  have hb : time x (i+1) ≤ (Entropy.h+1)*size (i+1) :=
    ((div_le_iff₀ (by positivity : 0 < ((i+1:ℕ):ℝ))).mp h₃).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right two_pos.le) (by positivity))
  have hw : 0 < edge 2 (i+1) := by
    have := Resolution.log_count (i+1)
    unfold edge
    linarith only [this,log_pos this]
  have hv := Streak.level_bound (by positivity) hb hm (by linarith)
  rw [show Entropy.h+1+3 = Entropy.h+4 by ring] at hv
  refine ⟨hm,hm',?_⟩
  have he' : time x (i+1)-L-2 < m ε := by unfold m; linarith
  linarith only [hi,hv,he']

end
end Tidal.Budget
