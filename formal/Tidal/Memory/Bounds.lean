import Tidal.Memory.Weight

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Memory
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Optical
open scoped Classical
variable {o : Orbit} {t c l s K U : ℝ} {g : FinalGauge o c}

variable {f : ℝ → ℝ} {b : ℝ}

theorem uniform (h : Travel o l) (hK : 0 ≤ K)
    (hf : Tendsto f atTop (𝓝 b)) (hs : 0 ≤ s)
    (he : ∀ t ≥ s, ∃ v, HasDerivAt f v t ∧ |v| ≤ K*o.R t) :
    |f s-b| ≤ K*(l-horizon o s) := by
  apply future_bound hf ((eventually_ge_atTop 0).mono fun _ ht =>
    mul_nonneg hK (h.left ht).le)
  intro t ht
  obtain ⟨_,hv,hw⟩ := he t ht
  exact ⟨_,_,hv,((dhorizon h.zero (hs.trans ht)).const_sub l).const_mul K,by simpa using hw⟩

theorem weighted (h : Travel o l) (g : FinalGauge o c) (hK : 0 ≤ K)
    (hf : Tendsto f atTop (𝓝 b)) (hs : 0 ≤ s)
    (he : ∀ t ≥ s, ∃ v, HasDerivAt f v t ∧ |v| ≤ K*(o.R t*band g t)) :
    |f s-b| ≤ K*(9/8*(l-horizon o s)*mean g s) := by
  apply future_bound (g := fun t => K*(9/8*(l-horizon o t)*mean g t)) hf
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have ha := h.left ht
    have := positive g (h.zero.le.trans ht)
    positivity
  intro t ht
  obtain ⟨_,hv,hw⟩ := he t ht
  obtain ⟨_,hx,hy⟩ := dtail h g (hs.trans ht)
  exact ⟨_,_,hv,hx.const_mul K,by simpa only [mul_neg] using hw.trans (mul_le_mul_of_nonneg_left hy hK)⟩

theorem short (h : Travel o l) (K : ℝ) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ t in atTop, K*(l-horizon o t) ≤ ε := by
  have hh := (h.limit.const_sub l).const_mul K
  rw [sub_self,mul_zero] at hh
  exact hh.eventually_le_const hp

end
end Tidal.Memory
