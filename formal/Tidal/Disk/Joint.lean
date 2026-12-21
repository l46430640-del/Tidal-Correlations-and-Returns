import Tidal.Disk.Cauchy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ X]

/-- Joint continuity of the spatial Fréchet derivative up to relative time
endpoints. Only continuity, never time differentiability, enters here. -/
theorem continuous_fderiv {S : Set ℝ} {O : Set (ℝ × X)} {u : ℝ → X → E}
    (hs : IsClosed S) (ho : IsOpen O)
    (hc : ContinuousOn (Function.uncurry u) ((S ×ˢ univ) ∩ O))
    (hd : ∀ t ∈ S, ∀ x, (t,x) ∈ O → DifferentiableAt ℂ (u t) x) :
    ContinuousOn (fun p : ℝ × X => fderiv ℂ (u p.1) p.2) ((S ×ˢ univ) ∩ O) := by
  rintro ⟨t,x⟩ ⟨⟨ht,_⟩,hx⟩
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hp : 0 < r/2 := by positivity
  let := FiniteDimensional.proper ℂ X
  let K := closedBall (t,x) r ∩ (S ×ˢ (univ : Set X))
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right (hs.prod isClosed_univ)
  have hu := hk.uniformContinuousOn_of_continuous
    (hc.mono (show K ⊆ _ from fun _ h => ⟨h.2,hb h.1⟩))

  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2 * (r/2)) (by positivity)
  refine ⟨min δ (r/2), lt_min hδ hp, ?_⟩
  rintro ⟨s,y⟩ ⟨⟨hs',_⟩,hy⟩ hsy
  obtain ⟨hδ',hr'⟩ := lt_min_iff.mp hsy
  have mem (a : ℝ) (b : X) (ha : a ∈ S) (hab : dist (a,b) (t,x) < r/2)
      (z : X) (hz : z ∈ closedBall (0:X) (r/2)) : (a,b+z) ∈ K := by
    refine ⟨mem_closedBall.mpr ?_,ha,mem_univ _⟩
    rw [Prod.dist_eq, max_lt_iff] at hab
    rw [Prod.dist_eq, max_le_iff]
    simp only [mem_closedBall, dist_zero_right] at hz
    refine ⟨hab.1.le.trans (by linarith), ?_⟩
    change dist (b + z) x ≤ r
    refine (dist_triangle _ b _).trans ?_
    rw [dist_eq_norm_sub, add_sub_cancel_left]
    linarith [show dist b x < r/2 from hab.2]
  have ht' := mem t x ht (by simpa using hp)
  have hs'' := mem s y hs' hr'
  let F := fun z => u s (y + z)
  let G := fun z => u t (x + z)
  have hdF : ∀ z ∈ closedBall (0:X) (r/2), DifferentiableAt ℂ F z :=
    fun z hz => (differentiableAt_comp_add_left _).mpr (hd s hs' _ (hb (hs'' z hz).1))
  have hdG : ∀ z ∈ closedBall (0:X) (r/2), DifferentiableAt ℂ G z :=
    fun z hz => (differentiableAt_comp_add_left _).mpr (hd t ht _ (hb (ht' z hz).1))
  have hf := cauchy (f := F-G) hp (by positivity : 0 ≤ ε/2 * (r/2))
    (fun z hz => (hdF _ hz).sub (hdG _ hz))
  have he : ‖fderiv ℂ (F-G) 0‖ ≤ ε/2 * (r/2) / (r/2) := by
    apply hf
    intro z hz
    replace hz := sphere_subset_closedBall hz
    rw [Pi.sub_apply, ← dist_eq_norm_sub]
    refine (h _ (hs'' _ hz) _ (ht' _ hz) ?_).le
    simpa only [Prod.dist_eq, dist_add_right] using hδ'
  rw [fderiv_sub (hdF 0 (mem_closedBall_self hp.le)) (hdG 0 (mem_closedBall_self hp.le)),
    mul_div_cancel_right₀ _ hp.ne'] at he
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (by simpa only [F, G, fderiv_comp_add_left, add_zero] using he)
    (half_lt_self hε)

end
end Tidal.Disk
