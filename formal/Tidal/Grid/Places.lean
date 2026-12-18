import Tidal.Grid.Radix
import Tidal.Streak.Scale

open Set Filter Topology Real
namespace Tidal.Grid
noncomputable section
open Entropy Crossover

variable {ι : Type*} {l : Filter ι} {R : ℕ} {u v : ι → ℝ} {p : ℝ}

/-- A ceiling costs at most one place, even when the target precision
is chosen afresh at each step. -/
theorem leading (hR : 1 < R) (hv : Tendsto v l atTop)
    (hu : Tendsto (fun i => u i/v i) l (𝓝 p)) (hp : 0 < p) :
    Tendsto (fun i => (places R (u i):ℝ)/(v i/log R)) l (𝓝 p) := by
  have hr : 0 < log R := log_pos (by exact_mod_cast hR)
  have hh : Tendsto (fun i => u i/v i+log R/v i) l (𝓝 p) := by
    simpa only [add_zero] using hu.add ((tendsto_const_nhds (x := log R)).div_atTop hv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hh
  · filter_upwards [hv.eventually (eventually_gt_atTop 0)] with i hi
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hr).mp (Nat.le_ceil _)) hi.le
  filter_upwards [hv.eventually (eventually_gt_atTop 0),hu.eventually_const_lt hp] with i hi ht
  have hh := (div_pos_iff_of_pos_right hi).mp ht
  have he := Nat.ceil_lt_add_one (div_nonneg hh.le hr.le)
  rw [div_div_eq_mul_div,← add_div]
  apply div_le_div_of_nonneg_right _ hi.le
  rw [places]
  linarith only [mul_lt_mul_of_pos_right he hr,div_mul_cancel₀ (u i) hr.ne']

variable {x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

/-- Translate from the known amplitude to the actual count of shared bits. -/
theorem common (ht : Track x Y D) (hR : 1 < R) {u : ℝ → ℝ}
    (hu : Tendsto (fun ε => u ε/log (m ε)) (𝓝[D] 0) (𝓝 p)) (hp : 0 < p) :
    Tendsto (fun ε => (places R (u ε):ℝ)/(log (gap x (Y ε))/log R)) (𝓝[D] 0) (𝓝 p) := by
  have hl := nhdsWithin_mono 0 ht.positive
  have hm := m_top.mono_left hl
  have hv := tendsto_log_atTop.comp hm
  have hh := ht.lifetime
  have hg := horizon_top.mono_left hl
  have ha := hh.log one_ne_zero
  have he : Tendsto (fun ε => log (gap x (Y ε))/log (m ε)) (𝓝[D] 0) (𝓝 1) := by
    have hf := ((ha.sub_const (log h)).div_atTop hv).const_add 1
    rw [add_zero] at hf
    refine hf.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 1),
      hh.eventually_const_lt zero_lt_one,hg.eventually (eventually_gt_atTop 0)] with ε he ht' hy
    have hs := (div_pos_iff_of_pos_right hy).mp ht'
    rw [log_div hs.ne' hy.ne',horizon,log_div (zero_lt_one.trans he).ne' hpos.ne']
    simp only [Function.comp_apply]
    field_simp [(log_pos he).ne']
    ring
  have hf := (leading hR hv hu hp).div he one_ne_zero
  rw [div_one] at hf
  refine hf.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 1)] with ε he
  simp only [Pi.div_apply,Function.comp_apply,div_div_eq_mul_div,div_mul_cancel₀ _ (log_pos he).ne']

theorem power (ht : Track x Y D) (hR : 1 < R) (hp : 0 < p) :
    Tendsto (fun ε => (places R (p*log (m ε)):ℝ)/(log (gap x (Y ε))/log R))
      (𝓝[D] 0) (𝓝 p) := by
  apply common ht hR _ hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(m_top.mono_left (nhdsWithin_mono 0 ht.positive)).eventually
    (eventually_gt_atTop 1)] with ε he
  exact (mul_div_cancel_right₀ _ (log_pos he).ne').symm

theorem critical (ht : Track x Y D) (hR : 1 < R) (b : ℝ) :
    Tendsto (fun ε => (places R (2*Streak.level 1 ε+b):ℝ)/(log (gap x (Y ε))/log R))
      (𝓝[D] 0) (𝓝 2) := by
  apply common ht hR _ two_pos
  have hv := tendsto_log_atTop.comp (m_top.mono_left (nhdsWithin_mono 0 ht.positive))
  have hu := (((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hv).const_add 1).const_mul 2).add
    ((tendsto_const_nhds (x := b)).div_atTop hv)
  simp only [add_zero,mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with ε he
  simp only [Function.comp_apply,id_eq,Streak.level,one_mul] at he ⊢
  field_simp

theorem early (ht : Track x Y D) (hR : 1 < R) :
    Tendsto (fun ε => (places R (m ε):ℝ)/(gap x (Y ε):ℝ)) (𝓝[D] 0) (𝓝 (h/log R)) := by
  have hm := m_top.mono_left (nhdsWithin_mono 0 ht.positive)
  have he : Tendsto (fun ε => m ε/m ε) (𝓝[D] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with ε hε using (div_self hε.ne').symm
  have hf := ((leading hR hm he zero_lt_one).div ht.lifetime one_ne_zero).mul_const (h/log R)
  rw [div_one,one_mul] at hf
  refine hf.congr' ?_
  have hr : 0 < log R := log_pos (by exact_mod_cast hR)
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with ε he
  simp only [Pi.div_apply,horizon]
  field_simp
  exact mul_div_mul_right _ _ hpos.ne'

end
end Tidal.Grid
