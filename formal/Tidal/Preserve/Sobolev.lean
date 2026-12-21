import Tidal.Preserve.Derivatives

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Preserve
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity
open scoped ContDiff Classical
variable {s : Model} {p : Point} {K : Set Point} {Y : ℕ → World}
  {hY : ∀ n, Solution s.P (Y n)}

open Stability (partials)
variable {F : ℕ → Scalar} {f : Scalar} {A P : ℝ}

theorem square (h : SmoothLimit atTop F f) (hp : 0 < P) (A : ℝ) (j : ℕ) :
    Tendsto (fun n => ∫ x in (0:ℝ)..P, (error (F n) f A j x)^2) atTop (𝓝 0) := by
  have hu := h.uniform (List.replicate j (0,1)) _ ((isCompact_Icc (a := 0) (b := P)).image
    (show Continuous (fun x : ℝ => (A,x)) from continuous_const.prodMk continuous_id))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := √(ε/P)/2
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ^2*|P-0| < ε := by
    rw [sub_zero,abs_of_pos hp,show δ^2 = ε/P/4 by
      unfold δ
      rw [div_pow,sq_sqrt (by positivity)]
      norm_num,div_right_comm,div_mul_cancel₀ _ hp.ne']
    linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hd] with n hn
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ he
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ Icc 0 P := (uIcc_of_le hp.le) ▸ uIoc_subset_uIcc hx
  have hv := hn _ (mem_image_of_mem _ hx')
  rw [dist_comm,Real.dist_eq] at hv
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs,error_eq (h.all _) h.smooth]
  exact pow_le_pow_left₀ (abs_nonneg _) hv.le 2

/-- Coordinate Sobolev distance on a marked slice, per unit
coordinate area of the symmetry orbits. -/
def distance (f g : Scalar) (P A : ℝ) (k : ℕ) :=
  √(∑ j ∈ Finset.range (k+1), ∫ x in (0:ℝ)..P, (error f g A j x)^2)

theorem sobolev (h : SmoothLimit atTop F f) (hp : 0 < P) (A : ℝ) (k : ℕ) :
    Tendsto (fun n => distance (F n) f P A k) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero,sqrt_zero] using!
    (tendsto_finsetSum (Finset.range (k+1)) (fun j _ => square h hp A j)).sqrt

end
end Tidal.Preserve
