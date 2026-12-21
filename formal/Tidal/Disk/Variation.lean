import Tidal.Disk.Joint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ X]
variable {U : Set X} {f : X → E}

theorem continuous_gradient (ho : IsOpen U)
    (hf : ∀ x ∈ U, DifferentiableAt ℂ f x) : ContinuousOn (fderiv ℂ f) U := by
  let u := fun (_ : ℝ) => f
  have h := continuous_fderiv (S := univ) (O := univ ×ˢ U) (u := u)
    isClosed_univ (isOpen_univ.prod ho)
    (fun _ hp => (hf _ hp.2.2).continuousAt.comp continuousAt_snd |>.continuousWithinAt)
    (fun _ _ _ hx => hf _ hx.2)
  exact h.comp (continuousOn_const.prodMk continuousOn_id)
    (fun x hx => ⟨⟨mem_univ 0, mem_univ x⟩, mem_univ _, hx⟩)

/-- A spatial derivative of a holomorphic family is again jointly holomorphic,
including in every auxiliary complex parameter. -/
theorem variation [CompleteSpace E] (v : X) (ho : IsOpen U)
    (hf : ∀ x ∈ U, DifferentiableAt ℂ f x) {x : X} (hx : x ∈ U) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  let := NormedSpace.restrictScalars ℝ ℂ X
  let := FiniteDimensional.proper ℂ X
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hp : 0 < r/2 := by positivity
  have hu := (isCompact_closedBall x r).uniformContinuousOn_of_continuous
    ((continuous_gradient ho hf).mono hs)
  obtain ⟨w, hw⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0 : ℂ))
  have ht := ((tendsto_nhdsWithin_iff.mp hw).1.smul_const v)
  rw [zero_smul] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ht.eventually (ball_mem_nhds _ hp)).and
    (hw.eventually self_mem_nhdsWithin))
  let z (n : ℕ) := w (n + N)
  have hz (n : ℕ) : ‖z n • v‖ < r/2 ∧ z n ≠ 0 := by
    simpa only [mem_ball, dist_zero_right, mem_compl_iff, mem_singleton_iff] using!
      hN (n + N) (Nat.le_add_left _ _)
  have hb {y : X} (hy : y ∈ ball x (r/2)) : ball y (r/2) ⊆ closedBall x r := by
    intro a ha
    rw [mem_ball] at ha hy
    rw [mem_closedBall]
    linarith [dist_triangle a y x]
  let F (n : ℕ) (y : X) := (z n)⁻¹ • (f (y + z n • v) - f y)
  have hd (n : ℕ) (y : X) (hy : y ∈ ball x (r/2)) :
      DifferentiableAt ℂ (F n) y := by
    have hm := hs (hb hy (show y + z n • v ∈ ball y (r/2) by
      simpa [mem_ball,dist_eq_norm] using (hz n).1))
    exact ((differentiableAt_comp_add_right _ |>.mpr (hf _ hm)).sub
      (hf _ (hs (hb hy (mem_ball_self hp))))).const_smul _
  apply uniform_holo isOpen_ball hd _ (mem_ball_self hp)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let e := ε / (‖v‖ + 1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu e he
  filter_upwards [(ht.comp (tendsto_add_atTop_nat N)).eventually
    (ball_mem_nhds _ hδ)] with n hn y hy
  have hv : y + z n • v ∈ ball y (min δ (r/2)) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact lt_min (by simpa only [mem_ball,dist_zero_right] using! hn) (hz n).1
  have h0 := mem_ball_self (x := y) (lt_min hδ hp)
  have hsub := (ball_subset_ball (min_le_right δ (r/2)) (x := y)).trans (hb hy)
  have hdiff := (convex_ball y (min δ (r/2))).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℂ) (φ := fderiv ℂ f y) (C := e) (fun a ha => hf a (hs (hsub ha)))
    (fun a ha => by
      rw [← dist_eq_norm_sub]
      exact (h _ (hsub ha) _ (hsub h0) (lt_min_iff.mp (mem_ball.mp ha)).1).le) h0 hv
  rw [add_sub_cancel_left, map_smul, norm_smul] at hdiff
  rw [dist_comm, dist_eq_norm_sub]
  unfold F
  rw [← inv_smul_smul₀ (hz n).2 (fderiv ℂ f y v), ← smul_sub, norm_smul, norm_inv]
  calc
    _ ≤ ‖z n‖⁻¹ * (e * (‖z n‖ * ‖v‖)) := by gcongr
    _ = e * ‖v‖ := by field_simp [(hz n).2]
    _ < e * (‖v‖ + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

end
end Tidal.Disk
