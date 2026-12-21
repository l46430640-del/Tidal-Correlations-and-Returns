import Tidal.Surge.Reservoir

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}
open Tidal.Frame
variable {θ : ℝ}

variable {f : ℝ → ℝ} {c : ℝ}

theorem finite (ht : o.a ≤ t) (hc : 0 ≤ c)
    (hf : ∀ u ≥ t, ∃ b, HasDerivAt f b u ∧ |b| ≤ c*lapse o u θ) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ u ≥ t, |f u-L| ≤ 8/3*c*reserve o θ u := by
  have he := (emptying o fun _ => θ).const_mul (8/3*c)
  rw [mul_zero] at he
  refine Horizon.convergence he ?_
  intro s hs v hv
  rw [abs_sub_comm]
  apply Liouville.variation hv
  intro w hw
  have hw' := hs.trans hw.1
  obtain ⟨b,hb,hu⟩ := hf w hw'
  obtain ⟨d,hd,hl,_⟩ := depletion (ht.trans hw') θ
  exact ⟨_,_,hb,hd.const_mul _,by linarith only [hu,mul_le_mul_of_nonneg_left hl hc]⟩

theorem all_labels (ht : o.a ≤ t) (θ : ℝ) : lapse o t θ ≤ √2*lapse o t (π/2) := by
  have hl := mul_pos (pow_pos (o.rpos ht) 2) (sqrt_pos.mpr (o.φpos ht))
  rw [lapse,lapse,mul_left_comm (√2)]
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [root,root,← sqrt_mul (by norm_num)]
  apply sqrt_le_sqrt
  simpa [cone] using cone_upper (o.s t) θ

theorem finite_causal (ht : o.a ≤ t)
    (hf : ∀ u ≥ t, ∃ b θ, HasDerivAt f b u ∧ |b| ≤ lapse o u θ) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ u ≥ t, |f u-L| ≤ 8/3*√2*reserve o (π/2) u := by
  refine finite ht (sqrt_nonneg _) fun u hu => ?_
  obtain ⟨b,θ,hb,h⟩ := hf u hu
  exact ⟨_,hb,h.trans (all_labels (ht.trans hu) θ)⟩

theorem lifetime (ht : o.a ≤ t) (hf : ∀ u ≥ t, HasDerivAt f (lapse o u θ) u) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧
      ∀ u ≥ t, L-f u ∈ Icc (2/3*reserve o θ u) (8/3*reserve o θ u) := by
  obtain ⟨L,hL,hb⟩ := finite (f := f) (θ := θ) ht zero_le_one fun u hu =>
    ⟨_,hf _ hu,by rw [abs_of_pos (lapse_pos (ht.trans hu) _),one_mul]⟩
  refine ⟨L,hL,fun u hu => ⟨?_,by linarith only [(abs_le.mp (hb u hu)).1]⟩⟩
  have he : -(0:ℝ) - -reserve o θ u ≤ 3/2*L - 3/2*f u := by
    refine le_of_tendsto_of_tendsto
      ((emptying o fun _ => θ).neg.sub_const (-reserve o θ u)) ((hL.const_mul (3/2)).sub_const (3/2*f u)) ?_
    filter_upwards [eventually_ge_atTop u] with w hw
    refine deriv_compare (f := fun v => -reserve o θ v) (g := fun v => 3/2*f v) hw ?_
    intro v hv
    obtain ⟨d,hd,_,hc⟩ := depletion (ht.trans (hu.trans hv.1)) θ
    exact ⟨_,_,hd.neg,(hf _ (hu.trans hv.1)).const_mul _,hc⟩
  linarith only [he]

end
end Tidal.Surge
