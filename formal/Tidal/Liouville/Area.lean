import Tidal.Liouville.Fiber

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

/-! Fixed radial initial state, fixed Killing momenta. The
particle map need only embed the lifted plane at finite times. -/

variable {a : Mark} {s t : ℝ} {x : Phase}

theorem Regular.add (ht : 0 < t) (hs : 0 < s) (hx : Regular a x t)
    (hy : Regular a (flow a t x) s) : Regular a x (s+t) := by
  obtain ⟨A,ha,ha'⟩ := hx
  obtain ⟨B,hb,hb'⟩ := hy
  rw [projection _ _ ht.le] at hb
  change HasFDerivAt (sheet a (Flux.flow t x.1) s) B (sheet a x.1 t x.2) at hb
  have hd := hb.comp x.2 ha
  refine ⟨B.comp A,?_,?_⟩
  · exact hd.congr_of_eventuallyEq
      (Eventually.of_forall fun y => sheet_add a x.1 y hs.le ht.le)
  · rw [← mat_det,mat_comp,Matrix.det_mul,mat_det,mat_det,ha',hb',mul_one]

theorem uniform_regular (a : Mark) {K : Set Phase} (hc : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ y ∈ K, ∀ u ∈ Ioo 0 ε, Regular a y u := by
  refine hc.induction_on (p := fun S => ∃ ε > (0 : ℝ), ∀ y ∈ S, ∀ u ∈ Ioo 0 ε, Regular a y u)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T hh ⟨ε,hε,hT⟩
    exact ⟨ε,hε,fun y hy => hT y (hh hy)⟩
  · rintro S T ⟨δ,hδ,hS⟩ ⟨ε,hε,hT⟩
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    rintro y (hy|hy) u hu
    · exact hS y hy u ⟨hu.1,hu.2.trans_le (min_le_left ..)⟩
    · exact hT y hy u ⟨hu.1,hu.2.trans_le (min_le_right ..)⟩
  intro x _
  obtain ⟨r,hr,ε,hε,he⟩ := local_regular a x
  exact ⟨Metric.ball x r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),ε,hε,he⟩

theorem regular (a : Mark) (x : Phase) (ht : 0 < t) : Regular a x t := by
  obtain ⟨ε,hε,hr⟩ :=
    uniform_regular a (isCompact_Icc.image_of_continuousOn (arc a x t).cont)
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : ∀ u ∈ Ioo 0 ε, Regular a (flow a s x) u :=
    hr _ (mem_image_of_mem _ hs)
  have hh : ∀ k : ℕ, ∀ u ∈ Ioc 0 t, u ≤ k*(ε/2) → Regular a x u := by
    intro k
    induction k with
    | zero => intro u hu h; norm_num at h; exact (hu.1.not_ge h).elim
    | succ k ih =>
      intro u hu h
      rcases lt_or_ge u ε with hl|hl
      · simpa using he 0 (left_mem_Icc.mpr ht.le) u ⟨hu.1,hl⟩
      rw [Nat.cast_succ,add_mul,one_mul] at h
      have hs : u-ε/2 ∈ Ioc 0 t := ⟨by linarith,by linarith [hu.2]⟩
      have h₁ := ih _ hs (by linarith)
      have h₂ := he _ (Ioc_subset_Icc_self hs) (ε/2) ⟨by linarith,by linarith⟩
      convert Regular.add hs.1 (half_pos hε) h₁ h₂ using 1
      ring
  obtain ⟨k,hk⟩ := exists_nat_gt (t/(ε/2))
  exact hh k t (right_mem_Ioc.mpr ht) ((div_lt_iff₀ (half_pos hε)).mp hk).le


theorem jacobian (a : Mark) (x : State) (ht : 0 ≤ t) (p : Plane) :
    ∃ D : Vertical, HasFDerivAt (sheet a x t) D p ∧ D.det = 1 := by
  rcases ht.eq_or_lt with rfl|h
  · rw [show sheet a x 0 = id from funext (sheet_zero a x)]
    exact ⟨_,hasFDerivAt_id ..,LinearMap.det_id⟩
  exact regular a (x,p) h

theorem continuous (a : Mark) (x : State) (ht : 0 ≤ t) : Continuous (sheet a x t) :=
  continuous_iff_continuousAt.mpr fun p => (jacobian a x ht p).choose_spec.1.continuousAt

theorem preserves (a : Mark) (x : State) (ht : 0 ≤ t) {S : Set Plane} (hS : MeasurableSet S) :
    volume (sheet a x t '' S) = volume S := by
  choose D hd h using jacobian a x ht
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (f' := D)
    (fun y _ => (hd y).hasFDerivWithinAt) (sheet_inj a x ht).injOn (fun _ => 1)
  simpa [h] using he

theorem preimage_le (a : Mark) (x : State) (ht : 0 ≤ t) {S : Set Plane} (hS : MeasurableSet S) :
    volume (sheet a x t ⁻¹' S) ≤ volume S := by
  rw [← preserves a x ht ((continuous a x ht).measurable hS)]
  exact measure_mono (image_preimage_subset ..)

/-- Domination at infinity only needs convergence. In particular
the limit need not have been shown injective or differentiable. -/
theorem limit_le (a : Mark) (x : State) {f : Plane → Plane}
    (hf : ∀ p, Tendsto (fun t => sheet a x t p) atTop (𝓝 (f p))) (S : Set Plane) :
    volume (f ⁻¹' S) ≤ volume S := by
  by_contra! hh
  obtain ⟨U,hu,ho,he⟩ := S.exists_isOpen_lt_of_lt _ hh
  let B (t : ℝ) := {p : Plane | ∀ s ≥ max 0 t, sheet a x s p ∈ U}
  have hm : Monotone B := by
    intro r t h p hp s hs
    exact hp s ((max_le_max le_rfl h).trans hs)
  have hs : f ⁻¹' S ⊆ ⋃ t, B t := by
    intro p hp
    obtain ⟨t,ht⟩ := eventually_atTop.1 ((hf p).eventually (ho.mem_nhds (hu hp)))
    exact mem_iUnion.mpr ⟨t,fun s hs => ht _ ((le_max_right _ _).trans hs)⟩
  apply he.not_ge
  refine (measure_mono hs).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun t => le_trans ?_ (preimage_le a x (le_max_left (0:ℝ) t) ho.measurableSet)
  exact measure_mono fun p hp => hp _ le_rfl

theorem limit_ae (a : Mark) (x : State) {f : Plane → Plane}
    (hf : ∀ p, Tendsto (fun t => sheet a x t p) atTop (𝓝 (f p))) (i : Fin 2)
    {P : ℝ → Prop} (hP : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ p ∂volume, P (f p i) := by
  rw [ae_iff] at hP ⊢
  refine le_zero_iff.mp ((limit_le a x hf (Function.eval i ⁻¹' {y | ¬P y})).trans ?_)
  rw [volume_pi]
  exact (Measure.pi_eval_preimage_null (α := fun _ : Fin 2 => ℝ)
    (fun _ => volume) (i := i) hP).le

end
end Tidal.Liouville
