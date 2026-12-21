import Tidal.Memory.Bounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Memory
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Optical
open scoped Classical
variable {o : Orbit} {t c l s K U : ℝ} {g : FinalGauge o c}

variable {x y : ℝ → ℝ}

def close (g : FinalGauge o c) (x y : ℝ → ℝ) (U t : ℝ) :=
  |x t| ≤ U ∧ |y t| ≤ mean g t*U

def step (g : FinalGauge o c) (x y : ℝ → ℝ) (K t : ℝ) :=
  ∀ U ≥ 0, close g x y U t → ∃ a b, HasDerivAt x a t ∧ HasDerivAt y b t ∧
    |a| ≤ K*U*o.R t ∧ |b| ≤ K*U*(o.R t*band g t)

theorem halve (h : Travel o l) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hs : 0 ≤ s) (hs' : 9/4*K*(l-horizon o s) ≤ 1)
    (hd : ∀ t ≥ s, step g x y K t)
    (he : ∀ t ≥ s, close g x y U t) : close g x y (U/2) s := by
  have hi (t : ℝ) (ht : s ≤ t) := hd t ht U hU (he t ht)
  have hm := positive g (h.zero.le.trans hs)
  constructor
  · have hv := uniform h (mul_nonneg hK hU) hx hs fun t ht => by
      obtain ⟨_,_,ha,_,hw,_⟩ := hi t ht
      exact ⟨_,ha,hw⟩
    rw [sub_zero] at hv
    linarith only [hv,hU,mul_le_mul_of_nonneg_right hs' hU]
  have hv := weighted h g (mul_nonneg hK hU) hy hs fun t ht => by
    obtain ⟨_,_,_,hb,_,hw⟩ := hi t ht
    exact ⟨_,hb,hw⟩
  rw [sub_zero] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hs' (mul_nonneg hU hm.le)]

theorem contract (h : Travel o l) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hd : ∀ᶠ t in atTop, step g x y K t) (he : ∀ᶠ t in atTop, close g x y U t) :
    ∀ᶠ t in atTop, x t = 0 ∧ y t = 0 := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 0).and ((short h (9/4*K) one_pos).and (hd.and he)))
  have hf (k : ℕ) : ∀ t ≥ s, close g x y (U*((1:ℝ)/2)^k) t := by
    induction k with
    | zero =>
      rw [pow_zero,mul_one]
      exact fun t ht => (hs t ht).2.2.2
    | succ k ih =>
      intro t ht
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact halve h hK (by positivity) hx hy (hs t ht).1 (hs t ht).2.1
        (fun u hu => (hs u (ht.trans hu)).2.2.1) (fun u hu => ih u (ht.trans hu))
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul U
  filter_upwards [eventually_ge_atTop s] with t ht
  have hx' := ge_of_tendsto hh (.of_forall fun k => (hf k t ht).1)
  have hy' := ge_of_tendsto (hh.const_mul (mean g t)) (.of_forall fun k => (hf k t ht).2)
  simpa using And.intro hx' hy'

end
end Tidal.Memory
