import Tidal.Rest.Covariance

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-! The value two is immaterial. Any fixed threshold strictly
above one separates the two classes on every sufficiently late
sequence, with the same time estimates. -/

variable {ι : Type} {l : Filter ι} {T a b : ι → ℝ} {W : ι → Mat} {fast : Prop}

namespace Forecast
variable (p : Forecast l T W a b fast) (ht : Tendsto T l atTop)
include p ht

theorem limit :
    Tendsto (fun i => 1/gain (W i)) l (𝓝 (if fast then 0 else 1)) ∧
    Tendsto (fun i => time (W i)/a i) l (𝓝 1) ∧
    Tendsto (fun i => time (W i)/b i) l (𝓝 1) := by
  refine ⟨?_,p.future.tends ht,p.next.tends ht⟩
  have hh := ((p.inverse.tends ht).sub_const 1).add_const (if fast then 0 else (1:ℝ))
  simpa only [add_sub_cancel_right,sub_add_cancel,sub_self,zero_add] using hh

theorem threshold {L : ℝ} (hL : 1 < L) : ∀ᶠ i in l, fast ↔ L ≤ gain (W i) := by
  have hg := (p.limit ht).1
  have hp := zero_lt_one.trans hL
  by_cases h : fast
  · rw [if_pos h] at hg
    filter_upwards [p.regular,hg.eventually_lt_const (one_div_pos.mpr hp)] with i hi he
    exact iff_of_true h ((one_div_lt_one_div (gain_pos hi.1) hp).mp he).le
  rw [if_neg h] at hg
  filter_upwards [p.regular,hg.eventually_const_lt ((div_lt_one hp).mpr hL)] with i hi he
  exact iff_of_false h ((one_div_lt_one_div hp (gain_pos hi.1)).mp he).not_ge

theorem launch :
    (fast → Tendsto (fun i => gain (W i)) l atTop) ∧
    (¬fast → Tendsto (fun i => gain (W i)) l (𝓝 1)) := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro L
    filter_upwards [p.threshold ht (show 1 < max 2 L from one_lt_two.trans_le (le_max_left ..))]
      with i hi using (le_max_right ..).trans (hi.mp h)
  intro h
  have hg := (p.limit ht).1
  rw [if_neg h] at hg
  simpa only [one_div,inv_inv,inv_one] using hg.inv₀ one_ne_zero

end Forecast

end
end Tidal.Rest
