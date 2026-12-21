import Tidal.KasnerChart.Whole

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

def logTime (h : Branch s.P s.g) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun t => -log (remain s t))
    (fun _ _ htu => neg_lt_neg (log_lt_log (remain_pos h _) (reverse h htu)))
    (fun y => by
      obtain ⟨x,hx,_⟩ := onto h (exp_pos (-y))
      exact ⟨x,by simp [hx]⟩)).toHomeomorph

theorem smooth_time (h : Branch s.P s.g) : ContDiff ℝ ∞ (remain s) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (derivative h t 0).differentiableAt,?_⟩
  rw [show deriv (remain s) = fun u => -s.N (u,0) from funext fun u => (derivative h u 0).deriv]
  exact (s.smooth_N.comp (contDiff_id.prodMk contDiff_const)).neg

def timeAt (h : Branch s.P s.g) (τ : ℝ) := (logTime h).symm (-log τ)

theorem smooth_inverse (h : Branch s.P s.g) :
    ContDiffOn ℝ ∞ (timeAt h) (Ioi 0) := by
  have hd : ContDiff ℝ ∞ ((logTime h).symm : ℝ → ℝ) := by
    refine (logTime h).contDiff_symm_deriv (f' := fun u => -(-total s/(2*density s.g u)))
      (fun u => neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr (total_pos h).ne')
        (mul_pos two_pos (positive s.g u)).ne')) (fun u => (log_rate h u).neg) ?_
    exact ((smooth_time h).log (fun u => (remain_pos h u).ne')).neg
  exact hd.comp_contDiffOn (contDiffOn_id.log fun _ hu => (mem_Ioi.mp hu).ne').neg

theorem time_left (h : Branch s.P s.g) (t : ℝ) : timeAt h (remain s t) = t :=
  (logTime h).symm_apply_apply t

theorem time_right (h : Branch s.P s.g) {τ : ℝ} (ht : 0 < τ) :
    remain s (timeAt h τ) = τ := by
  obtain ⟨t,rfl,_⟩ := onto h ht
  rw [time_left h]

end
end Tidal.KasnerChart
