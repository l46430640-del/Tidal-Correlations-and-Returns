import Tidal.Advance.Reserve

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Particle Tides Instant Spectral Watch

variable {A C x c : ℝ} {b : Logbook A C x} {g : Weaver.Metric}
  {M Y r : ℕ → ℝ} {N : ℕ → Mat}

namespace Logbook
open Snapshot
variable (b)

def Full (M : ℕ → ℝ) :=
  b.Within M ∧ Tendsto (fun i => M i / b.area i) atTop (𝓝 2)

theorem automatic (n : ℕ) {K : ℝ} (hk : 0 < K)
    (h : ∀ᶠ i in atTop, |Y i-b.area i| ≤ K*log (b.area i)) :
    b.Full (Snapshot.budget n ∘ Y) := by
  have ht : Tendsto b.area atTop atTop := b.era.late_time
  constructor
  · intro L hL
    filter_upwards [h,ht.eventually (reserve n hk L),
      (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with i hi hl hx
    have hd := pow_le_pow_right₀ hx (show 1 ≤ n+1 by omega)
    rw [pow_one] at hd
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hL.le)).trans (hl _ hi).1
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h,ht.eventually (reserve n hk 0),ht.eventually (eventually_gt_atTop 0),
    ht.eventually (Selection.log_dominated (n+2) ((2^(n+2)+2*K)/(ε/2)))] with i hi hc hp hv
  obtain ⟨ha,hb⟩ := hc _ hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (half_pos he)] at hv
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ hp,sub_lt_iff_lt_add,div_lt_iff₀ hp]
  change (-ε+2)*b.area i < Snapshot.budget n (Y i) ∧ Snapshot.budget n (Y i) < (ε+2)*b.area i
  constructor <;> linarith only [ha,hb,hv,mul_pos he hp]

theorem full_precision (h : b.Full M) : Watch.Precision M := by
  have ht : Tendsto b.area atTop atTop := b.era.late_time
  have he : ∀ᶠ i in atTop, b.area i ≤ M i := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),h.2.eventually_const_lt
      (by norm_num : (1:ℝ)<2)] with i hi hh
    simpa only [one_mul] using ((lt_div_iff₀ hi).mp hh).le
  refine ⟨tendsto_atTop_mono' _ he ht,?_⟩
  have hx := (b.proportion one_pos).growth
  refine squeeze_zero' ?_ ?_ hx
  · filter_upwards [he,ht.eventually (eventually_gt_atTop 0)] with i hi hp
    exact div_nonneg (log_size_pos i).le (hp.le.trans hi)
  filter_upwards [he,ht.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [one_mul]
  exact div_le_div_of_nonneg_left (log_size_pos i).le hp hi

end Logbook

end
end Tidal.Letter
