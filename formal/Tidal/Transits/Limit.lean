import Tidal.Transits.Impulse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage

theorem tail (a : Train) {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, P t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [((Orbit.sequence_atTop a.chain).comp
    (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop T)]
    with i hi t ht using hT t (hi.trans (arc_slot ht).1)

theorem moving (a : Train) {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ i in atTop, ∀ t ∈ zone a i, P t := by
  filter_upwards [tail a h,bands a] with i hi hh t ht using hi _ (hh.between ht).arc

theorem offset (hx : sin x ≠ 0) : ContinuousAt Taub.offset x := by
  have hp : 0 < 1+cos x := by nlinarith [sin_sq_add_cos_sq x,sq_pos_of_ne_zero hx]
  have hn := abs_pos.mpr hx
  have hc := (continuous_sin.abs.continuousAt.div
    (continuous_const.add continuous_cos).continuousAt hp.ne').log (div_pos hn hp).ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuous_sin.continuousAt.eventually_ne hx] with y hy
  exact (log_exp _).symm.trans (congrArg log (Taub.half_angle hy).1)

theorem bounded (h : 1 < x) : integral x ≤ log 3 := by
  have h₁ : 0 < x^2-x+1 := by nlinarith
  have h₂ := zero_lt_one.trans h
  exact log_le_log (by positivity) ((div_le_iff₀ h₁).mpr (by nlinarith [sq_nonneg (x-1)]))

theorem normal (a : Train) (hx : sin x ≠ 0) :
    Tendsto (fun i => Passage.impulse a i x - integral (Q a i)) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := ((vanishing a).const_mul 32).add ((scale_limit a |sin x|).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => abs_nonneg _) ((bands a).mono fun _ hi => hi.normal (abs_pos.mpr hx) le_rfl)

theorem finite (a : Train) (hx : sin x ≠ 0) :
    ∀ᶠ i in atTop, Passage.impulse a i x ≤ 3 := by
  filter_upwards [(normal a hx).eventually_le_const one_pos] with i hi
  linarith only [hi,bounded (high a i),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

end
end Tidal.Transits
