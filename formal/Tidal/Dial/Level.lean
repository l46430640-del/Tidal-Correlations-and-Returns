import Tidal.Dial.Reserve

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

open Entropy Crossover

namespace Tilt

def reserve (Y : ℝ) := Y/log Y^4

variable {A C x K : ℝ} {b : Logbook A C x} {Y m : ℕ → ℝ}

/-- The double logarithm of the distance runs at the entropy
rate even for the exceptional geodesics. -/
theorem level_rate {S : Set ℝ} (hr : Watch.Regular S) (hx : x ∈ S) (hk : 0 < K)
    (hy : ∀ᶠ i in atTop, Duration.Range K (b.area i) (Y i)) :
    Tendsto (fun i => log (Y i)/i) atTop (𝓝 h) := by
  obtain ⟨M,hM,hc⟩ := hr.increment
  apply Timing.limit (Z := fun _ => x) (N := id) (A := fun i => log (Y i))
    (K := 2*Duration.overhead (b.a.T 0) C K M 0+6) hr (.of_forall fun _ => hx) tendsto_id
  filter_upwards [hy,b.area_top.eventually (eventually_ge_atTop 4)] with i hi hp
  have hd := Duration.at_event b.track.tail (b.w.start i) hM (hc _ hx) hk
    (y := Y i) hi 0 i (Duration.energy b.chain (b.w.localize i))
  rwa [Duration.dial,zero_add,max_eq_right (by linarith only [hp,hi.1] : 1 ≤ Y i)] at hd

theorem precision (hm : Tendsto (fun i => log (m i)/i) atTop (𝓝 h))
    (hp : ∀ᶠ i in atTop, 0 < m i) : Watch.Precision m := by
  have he : ∀ᶠ i : ℕ in atTop, (i:ℝ) ≤ m i := by
    filter_upwards [hp,eventually_gt_atTop (0:ℕ),hm.eventually_const_lt (half_lt_self hpos),
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)) |>.eventually_lt_const (half_pos hpos)]
      with i hi hi' h₁ h₂
    have hx : 0 < (i:ℝ) := by positivity
    exact (log_le_log_iff hx hi).mp ((div_le_div_iff_of_pos_right hx).mp (h₂.le.trans h₁.le))
  refine ⟨tendsto_atTop_mono' _ he tendsto_natCast_atTop_atTop,squeeze_zero' ?_ ?_ log_size_zero⟩
  · filter_upwards [hp] with i hi using div_nonneg (log_size_pos i).le hi.le
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with i hi hn
  exact div_le_div_of_nonneg_left (log_size_pos i).le (by positivity) hi

theorem growth (hy : Tendsto Y atTop atTop)
    (he : Tendsto (fun i => log (Y i)/i) atTop (𝓝 h)) :
    Tendsto (fun i => log (reserve (Y i))/i) atTop (𝓝 h) := by
  have h₀ := tendsto_log_atTop.comp hy
  have ht := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h₀).mul he
  have hd := he.sub (ht.const_mul 4)
  rw [zero_mul,mul_zero,sub_zero] at hd
  apply hd.congr'
  filter_upwards [hy.eventually (eventually_gt_atTop 0),h₀.eventually (eventually_gt_atTop 0)]
    with i hi hi'
  change 0 < log (Y i) at hi'
  change log (Y i)/i-4*(log (log (Y i))/log (Y i)*(log (Y i)/i)) = _
  rw [div_mul_div_cancel₀ hi'.ne',reserve,log_div hi.ne' (by positivity),log_pow]
  push_cast
  ring

theorem level_top (hy : ∀ᶠ i in atTop, Duration.Range K (b.area i) (Y i)) :
    Tendsto Y atTop atTop :=
  tendsto_atTop_mono' _ (hy.mono fun _ h => h.1)
    (b.area_top.atTop_div_const (by norm_num : (0:ℝ) < 4))

theorem small (hk : 0 < K) (hy : ∀ᶠ i in atTop, Duration.Range K (b.area i) (Y i)) :
    Tendsto (fun i => reserve (Y i)/b.area i) atTop (𝓝 0) := by
  have ht := level_top hy
  have hh := tendsto_log_atTop.comp ht
  refine squeeze_zero' ?_ ?_ (hh.const_div_atTop (8*K))
  · filter_upwards [ht.eventually (eventually_gt_atTop 0),
      b.area_top.eventually (eventually_gt_atTop 0)] with i hi ha
    unfold reserve
    positivity
  filter_upwards [ht.eventually (eventually_ge_atTop 4),hy,
    b.area_top.eventually (eventually_ge_atTop 2)] with i hi he h₀
  have hp : 0 < b.area i := by linarith only [h₀]
  have hpos : 0 < Y i := by linarith only [hi]
  have hl : 0 < log (Y i) := log_pos (by linarith only [hi])
  have hc : log (b.area i) ≤ 2*log (Y i) := by
    rw [← show ((2:ℕ):ℝ) = 2 by norm_num,← log_pow]
    exact log_le_log hp (by nlinarith only [he.1,hi])
  change reserve (Y i)/b.area i ≤ 8*K/log (Y i)
  rw [reserve]
  calc
    _ ≤ K*b.area i*(2*log (Y i))^3/log (Y i)^4/b.area i := by
      gcongr
      exact he.2.trans (by gcongr; exact log_nonneg (one_le_two.trans h₀))
    _ = _ := by field_simp; ring

end Tilt

end
end Tidal.Letter
