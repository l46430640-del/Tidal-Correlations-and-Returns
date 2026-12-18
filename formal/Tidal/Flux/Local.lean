import Tidal.Flux.Divergence

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

open Metric BianchiIX

/-! Adapted from BianchiIX.Analysis.ODELocalFlow (see UPSTREAM-LICENSE).
Keep the matrix component of the local family, to identify its determinant. -/

theorem lifted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (hf : ContDiff ℝ 2 f) (x₀ : E) (t₀ : ℝ) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ (α : E × ℝ → E) (J : E × ℝ → E →L[ℝ] E),
      (∀ x ∈ ball x₀ r, α (x,t₀) = x ∧ J (x,t₀) = ContinuousLinearMap.id ℝ E ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          HasDerivAt (fun u => α (x,u)) (f (α (x,t))) t ∧
          HasDerivAt (fun u => J (x,u)) ((fderiv ℝ f (α (x,t))).comp (J (x,t))) t) ∧
      ∀ z ∈ ball x₀ r ×ˢ Ioo (t₀ - ε) (t₀ + ε), HasStrictFDerivAt α
        ((J z).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (f (α z)))) z := by
  let idE := ContinuousLinearMap.id ℝ E
  let T : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
    fun z => (f z.1, (fderiv ℝ f z.1).comp z.2)
  have hT : ContDiff ℝ 1 T :=
    ((hf.of_le (by norm_num)).comp contDiff_fst).prodMk
      (((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp contDiff_fst).clm_comp contDiff_snd)
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one
    (hT.contDiffAt (x := (x₀, idE)))
  obtain ⟨Φ, hΦ, L', hLip⟩ :=
    (hPL t₀).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hcΦ : ContinuousOn (fun z => Φ z.1 z.2)
      (closedBall (x₀, idE) r ×ˢ Icc (t₀ - ε) (t₀ + ε)) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ L'
      (fun x hx => HasDerivWithinAt.continuousOn (hΦ x hx).2) hLip
  have hxpair (x : E) (hx : x ∈ closedBall x₀ r) : (x, idE) ∈ closedBall (x₀, idE) r := by
    simpa only [mem_closedBall, dist_prod_same_right] using hx
  let α : E × ℝ → E := fun z => (Φ (z.1, idE) z.2).1
  let J : E × ℝ → E →L[ℝ] E := fun z => (Φ (z.1, idE) z.2).2
  have hc : ContinuousOn (fun z : E × ℝ => Φ (z.1, idE) z.2)
      (closedBall x₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) :=
    hcΦ.comp (by fun_prop : ContinuousOn (fun z : E × ℝ => ((z.1, idE), z.2))
      (closedBall x₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε))) (fun z hz => ⟨hxpair z.1 hz.1, hz.2⟩)
  have hode (x : E) (hx : x ∈ ball x₀ r) (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) :
      HasDerivAt (fun u => α (x, u)) (f (α (x, t))) t ∧
      HasDerivAt (fun u => J (x, u)) ((fderiv ℝ f (α (x, t))).comp (J (x, t))) t := by
    have H := ((hΦ (x, idE) (hxpair x (ball_subset_closedBall hx))).2 t
      (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact ⟨(ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t H,
      (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t H⟩
  have hα0 (x : E) (hx : x ∈ ball x₀ r) : α (x, t₀) = x :=
    congrArg Prod.fst (hΦ (x, idE) (hxpair x (ball_subset_closedBall hx))).1
  have hJ0 (x : E) (hx : x ∈ ball x₀ r) : J (x, t₀) = idE :=
    congrArg Prod.snd (hΦ (x, idE) (hxpair x (ball_subset_closedBall hx))).1
  refine ⟨r, hr, ε, hε, α, J, fun x hx => ⟨hα0 x hx,hJ0 x hx,hode x hx⟩, ?_⟩
  refine (contDiffOn_ode_family_with_derivative hf hε (continuous_fst.comp_continuousOn hc)
    ((continuous_snd.comp_continuousOn hc).mono
      (fun _ hz => ⟨ball_subset_closedBall hz.1, Ioo_subset_Icc_self hz.2⟩)) hα0 hJ0
    (fun x hx t ht => (hode x hx t ht).1) (fun x hx t ht => (hode x hx t ht).2)
    (L := L') ?_).2
  intro t ht
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  calc
    _ ≤ dist (Φ (x, idE) t) (Φ (y, idE) t) := le_max_left _ _
    _ ≤ L' * dist (x, idE) (y, idE) :=
      (hLip t (Ioo_subset_Icc_self ht)).dist_le_mul _ (hxpair x (ball_subset_closedBall hx))
        _ (hxpair y (ball_subset_closedBall hy))
    _ = _ := by rw [dist_prod_same_right]

def flow (t : ℝ) (x : State) := (State.solution x).choose t

@[simp] theorem flow_zero (x : State) : flow 0 x = x := (State.solution x).choose_spec.1

theorem dflow (x : State) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u => flow u x) (field (flow t x)) t :=
  (State.solution x).choose_spec.2 _ ht

theorem flow_add (x : State) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow (s+t) x = flow s (flow t x) := by
  apply State.unique (f := fun u => flow (u+t) x) (g := fun u => flow u (flow t x))
    (x := flow t x) (by simp) (flow_zero _) _ (fun _ hu => dflow _ hu) (show s ∈ Ici 0 from hs)
  exact fun u hu => HasDerivAt.comp_add_const u t (f := fun v => flow v x)
    (dflow x (add_nonneg hu ht))

theorem arc (x : State) (t : ℝ) : ODE.Arc field x t (fun u => flow u x) :=
  ⟨flow_zero x,fun _ hu => dflow x hu.1⟩

theorem flow_inj {t : ℝ} (ht : 0 ≤ t) : Function.Injective (flow t) := by
  intro x y he
  have hf := arc x t
  have hg := arc y t
  have hc := (isCompact_Icc.image_of_continuousOn hf.cont).union
    (isCompact_Icc.image_of_continuousOn hg.cont)
  obtain ⟨K,hK⟩ := (smooth (k := 1)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  have h := ODE_solution_unique_of_mem_Icc_left (v := fun _ => field) (s := fun _ =>
    (fun u => flow u x) '' Icc 0 t ∪ (fun u => flow u y) '' Icc 0 t) (fun _ _ => hK) hf.cont
    (fun _ hu => (dflow _ hu.1.le).hasDerivWithinAt)
    (fun _ hu => Or.inl (mem_image_of_mem _ (Ioc_subset_Icc_self hu))) hg.cont
    (fun _ hu => (dflow _ hu.1.le).hasDerivWithinAt)
    (fun _ hu => Or.inr (mem_image_of_mem _ (Ioc_subset_Icc_self hu))) he
  simpa using h (left_mem_Icc.mpr ht)

def track (z : State × ℝ) := flow z.2 z.1

def Regular (x : State) (t : ℝ) : Prop :=
  (∃ J : Tangent, HasStrictFDerivAt (flow t) J x ∧ J.det = 1) ∧
    ∃ D : State × ℝ →L[ℝ] State, HasStrictFDerivAt track D (x,t)

theorem local_regular (x : State) :
    ∃ r > (0:ℝ), ∃ ε > (0:ℝ), ∀ y ∈ ball x r, ∀ t ∈ Ioo 0 ε, Regular y t := by
  obtain ⟨r,hr,ε,hε,α,J,hα,hJ⟩ := lifted smooth x 0
  have ht (t : ℝ) (h : t ∈ Ioo 0 ε) (s : ℝ) (hs : s ∈ Icc 0 t) :
      s ∈ Ioo (0-ε) (0+ε) := ⟨by linarith [hs.1],by linarith [hs.2,h.2]⟩
  have he (z : State × ℝ) (hz : z ∈ ball x r ×ˢ Ioo 0 ε) : α z = track z := by
    have h : ODE.Arc field z.1 z.2 (fun u => α (z.1,u)) :=
      ⟨(hα z.1 hz.1).1,fun u hu => ((hα z.1 hz.1).2.2 u (ht _ hz.2 u hu)).1⟩
    exact h.unique (arc _ _) smooth (right_mem_Icc.mpr hz.2.1.le)
  refine ⟨r,hr,ε,hε,?_⟩
  intro y hy t h
  have h0 := (hα y hy).2.1
  have hh : (J (y,t)).det = 1 := by
    have hc (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt (fun u => (J (y,u)).det) 0 s :=
      constant_det ((hα y hy).2.2 s (ht t h s hs)).2
    have h1 := decreases h.1.le (f := fun u => (J (y,u)).det) (fun s hs => ⟨_,hc s hs,le_rfl⟩)
    have h2 := decreases h.1.le (f := fun u => -(J (y,u)).det)
      (fun s hs => ⟨_,(hc s hs).neg,by simp⟩)
    exact (le_antisymm h1 (neg_le_neg_iff.mp h2)).trans (by rw [h0]; exact LinearMap.det_id)
  have hj := (hJ (y,t) ⟨hy,ht _ h _ (right_mem_Icc.mpr h.1.le)⟩).congr_of_eventuallyEq
    (show α =ᶠ[𝓝 (y,t)] track from mem_of_superset ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      (show (y,t) ∈ ball x r ×ˢ Ioo 0 ε from ⟨hy,h⟩)) (fun z hz => he z hz))
  refine ⟨⟨J (y,t),?_,hh⟩,_,hj⟩
  have hp := hj.comp y ((hasStrictFDerivAt_id (𝕜 := ℝ) y).prodMk
    (hasStrictFDerivAt_const (𝕜 := ℝ) t y))
  convert hp using 1
  all_goals first | rfl | skip
  ext z
  simp

end
end Tidal.Flux
