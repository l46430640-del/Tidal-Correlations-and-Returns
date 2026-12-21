import Tidal.KasnerChart.Time

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

theorem compare (h : Branch s.P s.g) (ht : t ≤ u) :
    u+log (remain s u) ≤ t+log (remain s t) := by
  apply Turn.decreases (f := fun t => t+log (remain s t)) ht
  intro z _
  refine ⟨_,(hasDerivAt_id' z).add (log_rate h z),?_⟩
  obtain ⟨a,b,r⟩ := h.roots
  have hp := h.p_pos z
  have hn := positive s.g z
  rw [total_eq h z,← r.sum]
  field_simp
  linarith [(r.between z).2,r.positive]

theorem reverse (h : Branch s.P s.g) : StrictAnti (remain s) := by
  intro t u ht
  exact (Real.log_lt_log_iff (remain_pos h u) (remain_pos h t)).mp
    (by linarith [compare h ht.le])

theorem late (h : Branch s.P s.g) : Tendsto (remain s) atTop (𝓝 0) := by
  have he : Tendsto (fun t => log (remain s t)) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (log (remain s 0)-b)]
      with t ht hu
    linarith [compare h ht]
  simpa only [Function.comp_def,exp_log (remain_pos h _)] using Real.tendsto_exp_atBot.comp he

theorem onto (h : Branch s.P s.g) (hu : 0 < u) :
    ∃! t : ℝ, remain s t = u := by
  let b := |log (remain s 0)-log u|
  have hb := abs_nonneg (log (remain s 0)-log u)
  have hl := compare h (neg_nonpos.mpr hb)
  have hr := compare h hb
  have hc : Continuous (remain s) := continuous_iff_continuousAt.mpr
    (fun t => (derivative h t 0).continuousAt)
  have he : u ∈ Icc (remain s b) (remain s (-b)) := by
    have hx := le_abs_self (log (remain s 0)-log u)
    have hy := neg_le_abs (log (remain s 0)-log u)
    refine ⟨(Real.log_le_log_iff (remain_pos h b) hu).mp ?_,
      (Real.log_le_log_iff hu (remain_pos h (-b))).mp ?_⟩ <;> unfold b <;> linarith
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (neg_le_self hb) hc.continuousOn he
  exact ⟨t,ht,fun z hz => (reverse h).injective (hz.trans ht.symm)⟩

theorem clock (h : Branch s.P s.g) (t x : ℝ) : Replica.left s x t = remain s t := by
  have he (u : ℝ) : Replica.elapsed s x u = remain s s.A - remain s u := by
    have hc : ∀ t, HasDerivAt (fun y => Replica.elapsed s x y + remain s y) 0 t := fun y =>
      ((Replica.delapsed s x y).add (derivative h y x)).congr_deriv (add_neg_cancel _)
    have hh := conserved hc u s.A
    rw [show Replica.elapsed s x s.A = 0 by simp [Replica.elapsed]] at hh
    linarith
  have hd : Tendsto (Replica.elapsed s x) atTop (𝓝 (remain s s.A)) := by
    rw [funext he]
    simpa only [sub_zero] using (tendsto_const_nhds (x := remain s s.A)).sub (late h)
  rw [Replica.left,Replica.stop,hd.limUnder_eq,he]
  ring

end
end Tidal.KasnerChart
