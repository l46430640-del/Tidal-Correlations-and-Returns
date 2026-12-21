import Tidal.Marked.Data

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Marked
noncomputable section
open scoped NNReal

open Real Quadrature Reduced Regularity
open scoped ContDiff ENat
variable {P A K x t : ℝ} {b : Base} {g : World} {p : Weaver.Point}
variable {Y₀ : ℕ → World} {U : ℕ → Set ℝ} {Z : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

def length (A K : ℝ) (b : Base) (g : World) := fun x => width K (here A K b g (A,x))

def fraction (P A K : ℝ) (b : Base) (g : World) (S : Set ℝ) : ℝ :=
  (∫ x in Ico 0 P, S.indicator (Marked.length A K b g) x) /
  (∫ x in Ico 0 P, Marked.length A K b g x)

theorem Converges.uniform (h : Converges atTop A K b Y₀ g) (P : ℝ) :
    TendstoUniformlyOn (fun i => Marked.length A K b (Y₀ i)) (Marked.length A K b g)
      atTop (Icc 0 P) := by
  have hh := h.length.uniform [] _ ((isCompact_Icc (a := 0) (b := P)).image
    (show Continuous (fun x : ℝ => (A,x)) from continuous_const.prodMk continuous_id))
  exact fun _ hs => (hh _ hs).mono fun _ hi x hx => hi _ (mem_image_of_mem _ hx)

theorem total_pos (hp : 0 < P) (hf : ∀ x, 0 < f x) (hc : Continuous f) :
    0 < ∫ x in Ico 0 P, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun x => (hf x).le))
    (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self)]
  rw [show Function.support f = univ from Set.eq_univ_of_forall (fun x => (hf x).ne'),
    univ_inter,Real.volume_Ico,sub_zero]
  exact ENNReal.ofReal_pos.mpr hp

theorem volume_limit (hc : Continuous f) (hZ : ∀ i, Continuous (Z i))
    (ht : TendstoUniformlyOn Z f atTop (Icc 0 P))
    (hm : ∀ i, MeasurableSet (U i)) (he : ∀ᵐ x ∂volume, x ∈ Ico 0 P →
      ∀ᶠ i in atTop, x ∈ U i) :
    Tendsto (fun i => ∫ x in Ico 0 P, (U i).indicator (Z i) x)
      atTop (𝓝 (∫ x in Ico 0 P, f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖+1)
  · exact .of_forall fun i => ((hZ i).measurable.indicator (hm i)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ zero_lt_one] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    by_cases hu : x ∈ U i
    · rw [indicator_of_mem hu]
      have hd := (hi x (Ico_subset_Icc_self hx)).le
      rw [dist_comm,dist_eq_norm] at hd
      exact
        calc ‖Z i x‖ ≤ ‖f x‖ + ‖Z i x-f x‖ := by
               simpa using norm_add_le (f x) (Z i x-f x)
             _ ≤ ‖f x‖ + 1 := by gcongr
    rw [indicator_of_notMem hu,norm_zero]
    positivity
  · exact ((hc.norm.add continuous_const).integrableOn_Icc).mono_set Ico_subset_Icc_self
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ico] with x hx hx'
  exact (ht.tendsto_at (Ico_subset_Icc_self hx')).congr'
    ((hx hx').mono fun _ hi => (indicator_of_mem hi _).symm)

theorem Converges.fraction (h : Converges atTop A K b Y₀ g) (hp : 0 < P) (hK : 0 < K)
    (hm : ∀ i, MeasurableSet (U i)) (he : ∀ᵐ x ∂volume, x ∈ Ico 0 P →
      ∀ᶠ i in atTop, x ∈ U i) :
    Tendsto (fun i => Marked.fraction P A K b (Y₀ i) (U i)) atTop (𝓝 1) := by
  have hc : Continuous (Marked.length A K b g) :=
    h.length.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hu (i : ℕ) : Continuous (Marked.length A K b (Y₀ i)) :=
    (h.length.all i).continuous.comp (continuous_const.prodMk continuous_id)
  have h₀ := volume_limit hc hu (h.uniform P) hm he
  have h₁ := volume_limit hc hu (h.uniform P) (fun _ => MeasurableSet.univ)
    (ae_of_all _ fun _ _ => .of_forall fun _ => mem_univ _)
  simp only [indicator_univ] at h₁
  have hh := (total_pos hp (fun x => width_pos hK _) hc).ne'
  rw [← div_self hh]
  exact h₀.div h₁ hh

end
end Tidal.Marked
