import Tidal.Paths.Cone

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

variable {s : Model}

/-- Start an average just behind the chosen area time. Its variable
delay absorbs the change in the two axes of the velocity ellipse. -/
theorem Graph.watch (h : Graph s A B M x τ) (hm : Margin s A B M K L x)
    (hd : Short A B K δ) :
    Focus.Watch s A B (smooth A B K δ x) (smooth A B K δ τ)
      (derivative A K δ x) (derivative A K δ τ) := by
  refine ⟨fun _ ht => (hd.diff h.cont.1 ht).continuousAt.continuousWithinAt,
    fun _ ht => (hd.diff h.cont.2 ht).continuousAt.continuousWithinAt,
    hd.regular h.cont.1,hd.regular h.cont.2,fun _ ht => hd.diff h.cont.1 (Ioo_subset_Icc_self ht),
    fun _ ht => hd.diff h.cont.2 (Ioo_subset_Icc_self ht),?_⟩
  intro t ht
  let i := start A K δ t
  have hh : i < i+δ := lt_add_of_pos_right i hd.width
  have he := h.secant i (hd.sub ht (left_mem_Icc.mpr hh.le)) (i+δ)
    (hd.sub ht (right_mem_Icc.mpr hh.le)) hh _ _ (fun _ hi =>
      ⟨hm.compare h hd ht hi hm.light (fun _ => a_pos ..),hm.compare h hd ht hi hm.lapse s.Npos⟩)
  rw [add_sub_cancel_left] at he
  exact cone s _ (fast hd.width he)

theorem Graph.duration (h : Graph s A B M x τ) (hab : A < B)
    (hc : Focus.Collar s A k b c) (hk : 0 < k) (hm : ∀ y, k ≤ s.theta (A,y)) :
    τ B - τ A ≤ (3-Focus.gap k b c)/k := by
  obtain ⟨K,L,hL⟩ := h.margin hab
  apply le_of_tendsto ((h.converges hL.pos hL.span (right_mem_Icc.mpr hab.le)).sub
    (h.converges hL.pos hL.span (left_mem_Icc.mpr hab.le)))
  filter_upwards [short hL.pos hL.span] with δ hd
  exact (h.watch hL hd).duration hab hc hk hm

end
end Tidal.Paths
