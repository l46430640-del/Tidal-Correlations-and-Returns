import Tidal.Dial.Level

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

open Entropy
variable {g : Weaver.Metric} {A C x : ℝ} {b : Logbook A C x}
  {τ L m : ℕ → ℝ} {N : ℕ → Mat}

def effort (N : Mat) := Tilt.reserve (level N)

namespace Actual
variable (p : Actual g b)
include p

theorem prescribed (f : Axes b) (hx : Watch.Typical x)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    (hL : ∀ᶠ i in atTop, 0 ≤ L i)
    (hn : ∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ exp (L i))
    (hp : Watch.Precision m) (h : b.Within (fun i => m i+L i)) :
    b.Ahead (fun i => Dial.q (N i)-1) m := by
  obtain ⟨K,hk,k⟩ := p.protection
  refine Logbook.consume hk hx hL hn hp h ?_
  filter_upwards [k,ht] with i hi ht' using fun h' => (hi f _ ht' _ h').2.2

/-- Only the report enters the rule. Its error may grow like
exp(r T) with any r below 2. -/
theorem universal (f : Axes b) (hx : Watch.Typical x)
    {S : Set ℝ} (hr : Watch.Regular S) (hz : x ∈ S)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    {r : ℝ} (hu : r < 2)
    (hn : ∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ exp (r*b.area i)) :
    b.Ahead (fun i => Dial.q (N i)-1) (effort ∘ N) ∧
    Tendsto (fun i => log (effort (N i))/i) atTop (𝓝 h) ∧
    Tendsto (fun i => effort (N i)/b.area i) atTop (𝓝 0) := by
  let a := max 0 r
  have ha : a < 2 := max_lt two_pos hu
  have he : ∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ exp (a*b.area i) := by
    filter_upwards [hn,b.area_top.eventually (eventually_ge_atTop 0)] with i hi hp
    exact hi.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) hp))
  obtain ⟨K,hk,hk'⟩ := p.level_range f ht he (b.within ha)
  have hy := Tilt.level_top hk'
  have h₀ := Tilt.growth hy (Tilt.level_rate hr hz hk hk')
  have h₁ := Tilt.small hk hk'
  have hp : Watch.Precision (effort ∘ N) := by
    refine Tilt.precision h₀ ?_
    filter_upwards [hy.eventually (eventually_gt_atTop 1)] with i hi
    have := log_pos hi
    exact div_pos (zero_lt_one.trans hi) (by positivity)
  refine ⟨p.prescribed f hx ht ?_ he hp ?_,h₀,h₁⟩
  · filter_upwards [b.area_top.eventually (eventually_ge_atTop 0)] with i hi
    exact mul_nonneg (le_max_left ..) hi
  obtain ⟨v,hv,hv'⟩ := exists_between ha
  intro D hD
  filter_upwards [b.within hv' D hD,h₁.eventually_lt_const (sub_pos.mpr hv),
    b.area_top.eventually (eventually_gt_atTop 0)] with i hi hb hc
  have hh : effort (N i) < (v-a)*b.area i := (div_lt_iff₀ hc).mp hb
  rw [Function.comp_apply]
  linarith only [hi,hh]

end Actual

end
end Tidal.Letter
