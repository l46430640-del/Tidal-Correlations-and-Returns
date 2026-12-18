import Tidal.Tube.Border

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The ideal residual distribution has no atoms. Its absolute
distribution function is Lipschitz on the whole real line. -/

def pass (t : ℝ) (q : Pair) : ℝ := if |F q.1 q.2| ≤ t then 1 else 0

theorem pass_bound (t : ℝ) (q : Pair) : |pass t q| ≤ 1 := by
  unfold pass
  split <;> norm_num

theorem pass_mass (t : ℝ) : (∫ q, pass t q ∂invariant) = probability t := by
  have he : pass t =ᵐ[invariant] (window t).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [valid_inv] with q hq
    simp [pass,Set.indicator,window,hq.1.1.1,hq.1.1.2,hq.2.1.1,hq.2.1.2]
  rw [integral_congr_ae he]
  exact integral_indicator_one (window_meas t)

theorem no_atoms (t : ℝ) : ∀ᵐ q ∂invariant, |F q.1 q.2| ≠ t := by
  have h : invariant (border t 0) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top invariant (border t 0))).mp
    exact le_antisymm ((border_bound le_rfl t).trans_eq (mul_zero _)) measureReal_nonneg
  filter_upwards [valid_inv,measure_eq_zero_iff_ae_notMem.mp h] with q hq he ht
  exact he (edge_mem hq.1.1 hq.2.1 (by rw [ht,sub_self,abs_zero]))

theorem pass_cont (t : ℝ) : ∀ᵐ q ∂invariant, ContinuousAt (pass t) q := by
  filter_upwards [valid_inv,no_atoms t] with q hq ht
  have h₁ := sub_pos.mpr (sq_range hq.1.1).1
  have h₂ := sub_pos.mpr (sq_range hq.2.1).1
  have hc : ContinuousAt (fun p : Pair => |F p.1 p.2|) q := by
    unfold F P E Calibration.residual root hit era
    fun_prop (disch := first | positivity | norm_num)
  rcases ht.lt_or_gt with h|h
  · exact (continuousAt_const (y := (1:ℝ))).congr
      ((hc.eventually_le_const h).mono fun p hp => (if_pos hp).symm)
  exact (continuousAt_const (y := (0:ℝ))).congr
    ((hc.eventually_const_lt h).mono fun p hp => (if_neg (not_le.mpr hp)).symm)

theorem distribution_diff (s t : ℝ) : probability s - probability t ≤ 8*|s-t| := by
  have h : window s ⊆ window t ∪ border t |s-t| := by
    rintro p ⟨hp,hq,hs⟩
    rcases le_or_gt |F p.1 p.2| t with ht|ht
    · exact Or.inl ⟨hp,hq,ht⟩
    refine Or.inr (edge_mem hp hq ?_)
    rw [abs_of_pos (sub_pos.mpr ht)]
    exact (sub_le_sub hs (le_refl t)).trans (le_abs_self _)
  have hu := (measureReal_mono (μ := invariant) h).trans (measureReal_union_le ..)
  unfold probability
  linarith only [hu,border_bound (abs_nonneg (s-t)) t]

theorem distribution_lipschitz : LipschitzWith 8 probability := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := distribution_diff t s
  rw [abs_sub_comm] at h
  norm_num only [Real.dist_eq,NNReal.coe_ofNat]
  exact abs_le.mpr ⟨by linarith only [h],distribution_diff s t⟩

theorem probability_high : Tendsto probability atTop (𝓝 1) := by
  have hm (t : ℝ) : Measurable (pass t) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measured) measurable_const)
      measurable_const measurable_const
  have hh : Tendsto (fun t => ∫ q, pass t q ∂invariant) atTop
      (𝓝 (∫ _ : Pair, (1:ℝ) ∂invariant)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun t => (hm t).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun q => by rw [Real.norm_eq_abs]; exact pass_bound t q)
      (integrable_const _) (.of_forall fun q => ?_)
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop |F q.1 q.2|).mono
      fun _ ht => (if_pos ht).symm)
  simpa only [pass_mass,integral_const,probReal_univ,one_smul] using hh

theorem probability_le_one (u : ℝ) : probability u ≤ 1 := by
  simp [probability]

end
end Tidal.Tube
