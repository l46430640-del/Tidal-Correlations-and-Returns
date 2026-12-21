import Tidal.Pilot.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}
open Form Liouville
namespace System
variable (d : System P) {y z : Phase} {α β : ℝ → Phase} {p₁ : Plane}

theorem link (ht : 0 ≤ t) (hs : 0 ≤ s) (hy : d.Regular y t)
    (hz : d.Regular (d.flow t y) s) : d.Regular y (s+t) := by
  obtain ⟨A,ha,ha'⟩ := hy
  obtain ⟨B,hb,hb'⟩ := hz
  rw [d.proj _ ht] at hb
  change HasFDerivAt (d.step (y.1+t) s) B (d.step y.1 t y.2) at hb
  refine ⟨B.comp A,?_,?_⟩
  · exact (hb.comp y.2 ha).congr_of_eventuallyEq
      (Eventually.of_forall fun z => d.step_add y.1 z hs ht)
  · rw [← mat_det,mat_comp,Matrix.det_mul,mat_det,mat_det,ha',hb',mul_one]

theorem uniform_step {K : Set Phase} (hc : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ y ∈ K, ∀ u ∈ Ico 0 ε, d.Regular y u := by
  refine hc.induction_on (p := fun S => ∃ ε > (0 : ℝ), ∀ y ∈ S, ∀ u ∈ Ico 0 ε, d.Regular y u)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T hh ⟨ε,hε,hT⟩
    exact ⟨ε,hε,fun y hy => hT y (hh hy)⟩
  · rintro S T ⟨δ,hδ,hS⟩ ⟨ε,hε,hT⟩
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    rintro y (hy|hy) u hu
    · exact hS y hy u ⟨hu.1,hu.2.trans_le (min_le_left ..)⟩
    · exact hT y hy u ⟨hu.1,hu.2.trans_le (min_le_right ..)⟩
  intro x _
  obtain ⟨r,hr,ε,hε,he⟩ := d.local_step x
  exact ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),ε,hε,he⟩

theorem regular (x : Phase) (ht : 0 ≤ t) : d.Regular x t := by
  obtain ⟨ε,hε,hr⟩ :=
    d.uniform_step (isCompact_Icc.image_of_continuousOn (d.arc x t).cont)
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : ∀ u ∈ Ico 0 ε, d.Regular (d.flow s x) u :=
    hr _ (mem_image_of_mem _ hs)
  obtain ⟨k,hk⟩ := exists_nat_gt (t/(ε/2))
  have hh : ∀ n : ℕ, ∀ u ∈ Icc 0 t, u < n*(ε/2) → d.Regular x u := by
    intro n
    induction n with
    | zero => intro u hu h; norm_num at h; exact (h.not_ge hu.1).elim
    | succ n ih =>
      intro u hu h
      rcases lt_or_ge u ε with hl|hl
      · simpa using he 0 (left_mem_Icc.mpr ht) u ⟨hu.1,hl⟩
      rw [Nat.cast_succ,add_mul,one_mul] at h
      have hs : u-ε/2 ∈ Icc 0 t := ⟨by linarith,by linarith [hu.2]⟩
      have h₁ := ih _ hs (by linarith)
      have h₂ := he _ hs (ε/2) ⟨by linarith,by linarith⟩
      convert d.link hs.1 (half_pos hε).le h₁ h₂ using 1
      ring
  exact hh k t (right_mem_Icc.mpr ht) ((div_lt_iff₀ (half_pos hε)).mp hk)

theorem jacobian (ht : A ≤ t) (p : Plane) :
    ∃ D : Vertical, HasFDerivAt (d.launch A t) D p ∧ D.det = 1 :=
  d.regular (A,p) (sub_nonneg.mpr ht)

theorem continuous (ht : A ≤ t) : Continuous (d.launch A t) :=
  continuous_iff_continuousAt.mpr fun p => (d.jacobian ht p).choose_spec.1.continuousAt

theorem preserves (ht : A ≤ t) {S : Set Plane} (hS : MeasurableSet S) :
    volume (d.launch A t '' S) = volume S := by
  choose D hd h using d.jacobian ht
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (f' := D)
    (fun y _ => (hd y).hasFDerivWithinAt) (d.step_inj A (sub_nonneg.mpr ht)).injOn (fun _ => 1)
  simpa [h] using he

theorem preimage (ht : A ≤ t) {S : Set Plane} (hS : MeasurableSet S) :
    volume (d.launch A t ⁻¹' S) ≤ volume S := by
  rw [← d.preserves ht ((d.continuous ht).measurable hS)]
  exact measure_mono (image_preimage_subset ..)

end System

end
end Tidal.Pilot
