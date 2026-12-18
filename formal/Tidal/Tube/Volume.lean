import Tidal.Tube.Slice

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The pole causes no loss in the thin limit. A uniform bound on
the length of each section suffices for dominated convergence. -/

def coefficient := ∫ x, density x ∂γ

theorem scaled_bound {t : ℝ} (ht : 0 < t) (x : ℝ) : Mixing.row (window t) x/t ≤ 4 :=
  (div_le_iff₀ ht).mpr (row_bound ht.le x)

theorem volume_limit :
    Tendsto (fun t => probability t / t) (𝓝[>] 0) (𝓝 coefficient) := by
  simp_rw [mass,← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4)
    (Eventually.of_forall fun t =>
      ((Mixing.row_meas (window_meas t)).div_const t).aestronglyMeasurable) ?_
    (integrable_const _) (ae_gaussMeasure_mem_unit.mono fun _ hx => slice_limit hx)
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine Eventually.of_forall fun x => ?_
  have ht' : 0 < t := ht
  rw [Real.norm_of_nonneg (div_nonneg (show 0 ≤ Mixing.row (window t) x from
    measureReal_nonneg) ht'.le)]
  exact scaled_bound ht' _

theorem density_integrable : Integrable density γ := by
  have hm : Measurable density := by unfold density speed gaussWeight; fun_prop
  refine (integrable_const (4:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_gaussMeasure_mem_unit] with x hx
  rw [Real.norm_of_nonneg (density_pos hx).le]
  exact le_of_tendsto (slice_limit hx) (eventually_mem_nhdsWithin.mono fun _ ht => scaled_bound ht _)

theorem coefficient_pos : 0 < coefficient := by
  have hp : ∀ᵐ x ∂γ, 0 < density x := ae_gaussMeasure_mem_unit.mono fun _ hx => density_pos hx
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) density_integrable).mpr
  rw [measure_congr (show Function.support density =ᵐ[γ] univ from
    ae_eq_univ.mpr (ae_iff.mp (hp.mono fun _ h => h.ne'))),measure_univ]
  exact zero_lt_one

theorem probability_nonneg (t : ℝ) : 0 ≤ probability t := measureReal_nonneg

theorem probability_mono : Monotone probability :=
  fun _ _ h => measureReal_mono fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans h⟩

theorem probability_bound {t : ℝ} (h : 0 ≤ t) : probability t ≤ 4*t := by
  simpa [probability,window,band] using band_bound h 0

theorem probability_zero : probability 0 = 0 :=
  le_antisymm ((probability_bound le_rfl).trans_eq (mul_zero _)) (probability_nonneg _)

end
end Tidal.Tube
