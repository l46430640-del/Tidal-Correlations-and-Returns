import Tidal.Flux.Local

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! At each positive time the radial map embeds the whole state space
with Jacobian one. Surjectivity in backward time is unnecessary. -/

variable {x : State} {t s : ℝ}

theorem Regular.add (ht : 0 < t) (hs : 0 < s) (hx : Regular x t)
    (hy : Regular (flow t x) s) : Regular x (s+t) := by
  obtain ⟨A,ha,ha'⟩ := hx.1
  obtain ⟨⟨B,hb,hb'⟩,D,hD⟩ := hy
  refine ⟨⟨B.comp A,?_,by rw [det_comp,ha',hb',mul_one]⟩,?_⟩
  · exact (hb.comp x ha).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (flow_add y hs.le ht.le).symm)
  let g := fun z : State × ℝ => (flow t z.1,z.2-t)
  have h1 := ha.comp (x,s+t) (ContinuousLinearMap.fst ℝ State ℝ).hasStrictFDerivAt
  have h2 := ((ContinuousLinearMap.snd ℝ State ℝ).hasStrictFDerivAt (x := (x,s+t))).sub_const t
  have h3 : g (x,s+t) = (flow t x,s) := by simp [g]
  rw [← h3] at hD
  refine ⟨_,(hD.comp _ (h1.prodMk h2)).congr_of_eventuallyEq ?_⟩
  have he : t < (x,s+t).2 := lt_add_of_pos_left _ hs
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds he)] with z hz
  change flow (z.2-t) (flow t z.1) = flow z.2 z.1
  rw [← flow_add _ (sub_nonneg.mpr (le_of_lt hz)) ht.le,sub_add_cancel]

theorem uniform_regular {K : Set State} (hc : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ y ∈ K, ∀ u ∈ Ioo 0 ε, Regular y u := by
  refine hc.induction_on (p := fun S => ∃ ε > (0 : ℝ), ∀ y ∈ S, ∀ u ∈ Ioo 0 ε, Regular y u)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T hh ⟨ε,hε,hT⟩
    exact ⟨ε,hε,fun y hy => hT y (hh hy)⟩
  · rintro S T ⟨δ,hδ,hS⟩ ⟨ε,hε,hT⟩
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    rintro y (hy|hy) u hu
    · exact hS y hy u ⟨hu.1,hu.2.trans_le (min_le_left ..)⟩
    · exact hT y hy u ⟨hu.1,hu.2.trans_le (min_le_right ..)⟩
  intro x _
  obtain ⟨r,hr,ε,hε,he⟩ := local_regular x
  exact ⟨Metric.ball x r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),ε,hε,he⟩

theorem regular (x : State) (ht : 0 < t) : Regular x t := by
  obtain ⟨ε,hε,hr⟩ :=
    uniform_regular (isCompact_Icc.image_of_continuousOn (arc x t).cont)
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : ∀ u ∈ Ioo 0 ε, Regular (flow s x) u :=
    hr _ (mem_image_of_mem _ hs)
  have hh : ∀ k : ℕ, ∀ u ∈ Ioc 0 t, u ≤ k*(ε/2) → Regular x u := by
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

theorem differentiable (ht : 0 ≤ t) : Differentiable ℝ (flow t) := by
  rcases ht.eq_or_lt with rfl|h
  · simpa only [show flow 0 = id from funext flow_zero] using (differentiable_id (𝕜 := ℝ) (E := State))
  intro x
  obtain ⟨J,hJ,_⟩ := (regular x h).1
  exact hJ.hasFDerivAt.differentiableAt

theorem jacobian (ht : 0 ≤ t) (x : State) :
    (fderiv ℝ (flow t) x).det = 1 := by
  rcases ht.eq_or_lt with rfl|h
  · rw [show flow 0 = id from funext flow_zero,(hasFDerivAt_id (𝕜 := ℝ) x).fderiv]
    exact LinearMap.det_id
  obtain ⟨J,hJ,he⟩ := (regular x h).1
  rwa [hJ.hasFDerivAt.fderiv]

theorem measurable_image (ht : 0 ≤ t) {S : Set State} (hS : MeasurableSet S) :
    MeasurableSet (flow t '' S) :=
  hS.image_of_continuousOn_injOn (differentiable ht).continuous.continuousOn (flow_inj ht).injOn

theorem preserves (ht : 0 ≤ t) {S : Set State} (hS : MeasurableSet S) :
    volume (flow t '' S) = volume S := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (f' := fderiv ℝ (flow t)) (fun x _ => (differentiable ht x).hasFDerivAt.hasFDerivWithinAt)
    (flow_inj ht).injOn (fun _ => 1)
  simpa [jacobian ht] using h

end
end Tidal.Flux
