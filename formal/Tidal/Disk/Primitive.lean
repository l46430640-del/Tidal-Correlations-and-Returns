import Tidal.Disk.Segment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ X]

/-- Integrating a continuous family over a compact real interval preserves
joint holomorphic dependence in all the complex coordinates. -/
theorem deriv_integral {S : Set ℝ} {f : ℝ → X → E} {U : Set X} {a b : ℝ}
    (hs : IsClosed S) (ho : IsOpen U) (hab : a ≤ b) (hi : Icc a b ⊆ S)
    (hc : ContinuousOn (Function.uncurry f) (S ×ˢ U))
    (hd : ∀ t ∈ S, ∀ x ∈ U, DifferentiableAt ℂ (f t) x) {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ s in a..b, f s y) (∫ s in a..b, fderiv ℂ (f s) x) x ∧
    IntervalIntegrable (fun s => fderiv ℂ (f s) x) volume a b := by
  let := FiniteDimensional.proper ℂ X
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hg : ContinuousOn (fun p : ℝ × X => fderiv ℂ (f p.1) p.2) (S ×ˢ U) := by
    have he : (S ×ˢ univ) ∩ (univ ×ˢ U) = S ×ˢ U := by ext; simp
    rw [← he]
    exact continuous_fderiv hs (isOpen_univ.prod ho) (by rwa [he])
      (fun _ ht _ hy => hd _ ht _ hy.2)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x r)).exists_bound_of_continuousOn
    (hg.mono (prod_mono hi hu))

  have hif {y : X} (hy : y ∈ U) : IntegrableOn (fun t => f t y) (Ioc a b) :=
    (show ContinuousOn (fun t => f t y) (Icc a b) from hc.comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨hi ht,hy⟩)).integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hm : ContinuousOn (fun s => fderiv ℂ (f s) x) (Icc a b) :=
    hg.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨hi ht,hx⟩)
  refine ⟨?_,(hm.mono (by rw [uIcc_of_le hab])).intervalIntegrable⟩
  simp_rw [intervalIntegral.integral_of_le hab]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => f s y) (F' := fun y s => fderiv ℂ (f s) y)
    (bound := fun _ => M) (closedBall_mem_nhds x hr) ?_ (hif hx)
    ((hm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
    (integrableOn_const ?_) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (hif hy).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs' y hy
    exact hM (s,y) ⟨Ioc_subset_Icc_self hs',hy⟩
  · exact measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs' y hy
    exact (hd _ (hi (Ioc_subset_Icc_self hs')) _ (hu hy)).hasFDerivAt

theorem holo_integral {S : Set ℝ} {f : ℝ → X → E} {U : Set X} {a b : ℝ}
    (hs : IsClosed S) (ho : IsOpen U) (hab : a ≤ b) (hi : Icc a b ⊆ S)
    (hc : ContinuousOn (Function.uncurry f) (S ×ˢ U))
    (hd : ∀ t ∈ S, ∀ x ∈ U, DifferentiableAt ℂ (f t) x) {x : X} (hx : x ∈ U) :
    DifferentiableAt ℂ (fun y => ∫ s in a..b, f s y) x := by
  exact (deriv_integral hs ho hab hi hc hd hx).1.differentiableAt

variable {S : Set ℝ}

def primitive (I : Segment S) (f : ℝ → X → E) (t : ℝ) (x : X) :=
  ∫ r in I.a..t, f r x

omit [FiniteDimensional ℂ X] [NormedSpace ℂ X] in
theorem primitive_joint {U : Set X} (I : Segment S) {f : ℝ → X → E}
    (hc : ContinuousOn (Function.uncurry f) (S ×ˢ U)) :
    ContinuousOn (Function.uncurry (primitive I f)) (S ×ˢ U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F := fun (p : ↥(S ×ˢ U)) t => f (I.project t) p.val.2
  have hh : Continuous (Function.uncurry F) := by
    exact hc.comp_continuous ((I.cont.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      (fun p => ⟨I.mem _,p.1.property.2⟩)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := I.a) (μ := volume) hh (continuous_fst.comp continuous_subtype_val)).congr ?_
  intro p
  exact intervalIntegral.integral_congr fun t ht =>
    congrArg (fun s => f s p.val.2) (I.fix t (I.connected.uIcc_subset I.first.1 p.property.1 ht))

end
end Tidal.Disk
