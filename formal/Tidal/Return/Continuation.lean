import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

open Filter Set Metric Topology
namespace Tidal.ODE

/-! Continuation for a C1 vector field from compact containment of finite arcs. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {x : E} {u v : ℝ} {f g : ℝ → E}

structure Arc (F : E → E) (x : E) (u : ℝ) (f : ℝ → E) : Prop where
  init : f 0 = x
  trace : ∀ t ∈ Icc 0 u, HasDerivAt f (F (f t)) t

theorem Arc.restrict (h : Arc F x u f) (hv : v ≤ u) : Arc F x v f :=
  ⟨h.init,fun t ht => h.trace t (Icc_subset_Icc_right hv ht)⟩

theorem Arc.cont (h : Arc F x u f) : ContinuousOn f (Icc 0 u) :=
  fun t ht => (h.trace t ht).continuousAt.continuousWithinAt

theorem Arc.unique (hf : Arc F x u f) (hg : Arc F x u g) (h : ContDiff ℝ 1 F) :
    EqOn f g (Icc 0 u) := by
  have hc := (isCompact_Icc.image_of_continuousOn hf.cont).union
    (isCompact_Icc.image_of_continuousOn hg.cont)
  obtain ⟨K,hK⟩ := h.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ =>
    f '' Icc 0 u ∪ g '' Icc 0 u) (fun _ _ => hK) hf.cont
    (fun t ht => (hf.trace t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))) hg.cont
    (fun t ht => (hg.trace t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) (hf.init.trans hg.init.symm)

theorem Arc.concat (hf : Arc F x u f) (hg : Arc F (f u) v g) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ z, Arc F x (u+v) z := by
  let z := fun t => if t ≤ u then f t else g (t-u)
  have hl (t : ℝ) (ht : t ≤ u) : z t = f t := if_pos ht
  have hr (t : ℝ) (ht : u ≤ t) : z t = g (t-u) := by
    rcases ht.eq_or_lt with rfl | h
    · simp [z, hg.init]
    · exact if_neg h.not_ge
  refine ⟨z, (hl 0 hu).trans hf.init, ?_⟩
  intro t ht
  rcases lt_trichotomy t u with h | rfl | h
  · rw [hl _ h.le]
    exact (hf.trace t ⟨ht.1,h.le⟩).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds h] with s hs using hl s (le_of_lt hs))
  · have hd : HasDerivAt (fun s => g (s-t)) (F (f t)) t := by
      have hd := HasDerivAt.comp_sub_const t t (f := g) (f' := F (g (t-t)))
        (hg.trace _ (by simp [hv]))
      simpa [hg.init] using hd
    rw [hl _ le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    exact ((hf.trace t ⟨hu,le_rfl⟩).hasDerivWithinAt.congr hl (hl t le_rfl)).union
      (hd.hasDerivWithinAt.congr hr (hr t le_rfl))
  · rw [hr _ h.le]
    have hd := hg.trace (t-u) ⟨sub_nonneg.mpr h.le, by linarith [ht.2]⟩
    exact (hd.comp_sub_const t u).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds h] with s hs using hr s (le_of_lt hs))

variable [CompleteSpace E]

theorem uniform_step (h : ContDiff ℝ 1 F) {K : Set E} (hc : IsCompact K) :
    ∃ δ > (0:ℝ), ∀ y ∈ K, ∃ f, Arc F y δ f := by
  refine hc.induction_on (p := fun S => ∃ δ > (0:ℝ), ∀ y ∈ S, ∃ f, Arc F y δ f)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T hs ⟨δ,hδ,hh⟩
    exact ⟨δ,hδ,fun y hy => hh y (hs hy)⟩
  · rintro S T ⟨δ,hδ,hS⟩ ⟨ε,hε,hT⟩
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    rintro y (hy | hy)
    · obtain ⟨f,hf⟩ := hS y hy
      exact ⟨f,hf.restrict (min_le_left ..)⟩
    · obtain ⟨f,hf⟩ := hT y hy
      exact ⟨f,hf.restrict (min_le_right ..)⟩
  intro y _
  obtain ⟨r,hr,δ,hδ,hy⟩ :=
    (h.contDiffAt (x := y)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  refine ⟨closedBall y r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),
    δ/2, half_pos hδ, ?_⟩
  intro z hz
  obtain ⟨f,hf,hd⟩ := hy z hz
  exact ⟨f,hf,fun t ht => hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

def Confined (F : E → E) (x : E) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ K : Set E, IsCompact K ∧
    ∀ t ∈ Icc 0 B, ∀ f, Arc F x t f → f t ∈ K

theorem finite_time (h : ContDiff ℝ 1 F) (hc : Confined F x) (B : ℝ) (hb : 0 ≤ B) :
    ∃ f, Arc F x B f := by
  obtain ⟨K,hK,he⟩ := hc B hb
  obtain ⟨δ,hδ,hs⟩ := uniform_step h hK
  have ht : ∀ m : ℕ, ∃ f, Arc F x (min (m*δ) B) f := by
    intro m
    induction m with
    | zero =>
      obtain ⟨f,hf,_,hε,hd⟩ :=
        (h.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
      rw [Nat.cast_zero,zero_mul,min_eq_left hb]
      exact ⟨f,hf,fun t ht => hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    | succ m ih =>
      obtain ⟨f,hf⟩ := ih
      have hm : 0 ≤ min (m*δ) B := le_min (by positivity) hb
      obtain ⟨g,hg⟩ := hs _ (he _ ⟨hm,min_le_right ..⟩ f hf)
      obtain ⟨z,hz⟩ := hf.concat hg hm hδ.le
      refine ⟨z,hz.restrict ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      rcases min_choice (m*δ) B with hh | hh
      · rw [hh]; exact min_le_left ..
      · rw [hh]; exact (min_le_right ..).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨m,hm⟩ := exists_nat_gt (B/δ)
  simpa [min_eq_right ((div_lt_iff₀ hδ).mp hm).le] using ht m

theorem ray (h : ContDiff ℝ 1 F) (hc : Confined F x) :
    ∃ f : ℝ → E, f 0 = x ∧ ∀ t, 0 ≤ t → HasDerivAt f (F (f t)) t := by
  choose α hα using fun t : ℝ => finite_time h hc (max t 0 + 1)
    (by linarith [le_max_right t (0:ℝ)])
  let f := fun t => α (max t 0) t
  refine ⟨f, (hα _).init, ?_⟩
  intro t ht
  have he : f =ᶠ[𝓝 t] α (max t 0) := by
    by_cases he : t = 0
    · subst t
      filter_upwards [gt_mem_nhds (show (0:ℝ)<1 by norm_num)] with u hu
      rcases le_total u 0 with hn | hn
      · simp [f,max_eq_right hn]
      exact ((hα (max u 0)).restrict (v := u) (by simp [max_eq_left hn])).unique
        ((hα (max 0 0)).restrict (by simpa using hu.le)) h (right_mem_Icc.mpr hn)
    filter_upwards [lt_mem_nhds (lt_of_le_of_ne ht (Ne.symm he)),
      gt_mem_nhds (show t < t+1 by linarith)] with u hu hu'
    have h0 := le_of_lt hu
    exact ((hα (max u 0)).restrict (v := u) (by simp [max_eq_left h0])).unique
      ((hα (max t 0)).restrict (by simpa [max_eq_left ht] using le_of_lt hu')) h
        (right_mem_Icc.mpr h0)
  rw [he.eq_of_nhds]
  exact ((hα _).trace t ⟨ht,by simp [max_eq_left ht]⟩).congr_of_eventuallyEq he

end Tidal.ODE
