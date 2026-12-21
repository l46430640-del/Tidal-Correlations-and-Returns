import Tidal.Summits.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}
open Duration
variable {o : Orbit} {F : ℝ → ℝ}


theorem normal_limit (h : Tail o C) (hτ : 0 < τ)
    (hF : ∀ᶠ t in atTop, HasDerivAt F (lapse o t θ) t) :
    Tendsto (fun t => log (log (τ/remaining F t))/log (o.T t)) atTop (𝓝 1) := by
  obtain ⟨v,hv⟩ := eventually_atTop.mp (hF.and (eventually_ge_atTop o.a))
  obtain ⟨_,hl,hb⟩ := Surge.lifetime (hv v le_rfl).2 (fun t ht => (hv t ht).1)
  apply ratio_limit h one_pos hτ
  filter_upwards [eventually_ge_atTop v] with t ht
  rw [one_mul,remaining,hl.limUnder_eq]
  obtain ⟨hd,hu⟩ := reserves h (hv t ht).2 θ
  exact ⟨hd.trans (hb t ht).1,(hb t ht).2.trans (mul_le_mul_of_nonneg_left hu (by norm_num))⟩

open Particle

theorem flight_limit (h : Tail o C) (hτ : 0 < τ)
    {ξ : ℝ → ℝ} {V : ℝ → Velocity} (hg : Geodesic o ξ V) :
    Tendsto (fun t => log (log (τ/left o ξ V t))/log (o.T t)) atTop (𝓝 1) := by
  apply ratio_limit h (mul_pos two_pos (cap_pos (given o 0 (ξ 0) (V 0))
    (transverse o 0 (ξ 0) (V 0)))) hτ
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact ⟨lower_time h hg (fun _ hu => bound h hg hu) ht,
    ((finishes h hg).2 t ht).2.trans (le_mul_of_one_le_left (o.rpos (hg.zero.le.trans ht)).le
      (by norm_num))⟩

theorem transfer {E : Set ℝ} (he : Latitude.Frequency E (fun t => log (o.T t)) d)
    (hf : Tendsto (fun t => F t/log (o.T t)) atTop (𝓝 1)) :
    Latitude.Frequency E F d := by
  filter_upwards [he] with t₀ h₀
  have ht := h₀.div hf one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [o.T_atTop.eventually (eventually_gt_atTop 1)] with t hh
  exact div_div_div_cancel_right₀ (log_pos hh).ne' _ _

end
end Tidal.Summits
