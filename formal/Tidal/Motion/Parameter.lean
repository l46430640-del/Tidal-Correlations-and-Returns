import Tidal.Vacuum.Observer

open Set Filter Topology Real
namespace Tidal.Motion
noncomputable section
open Tidal.Frame Particle Tidal.Vacuum Weaver
open scoped Classical ContDiff

/-! Uniqueness after a change of clock. Neither clock needs an extension
to negative times, a uniform speed bound or an infinite range. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {T U : ℝ → ℝ} {f g : ℝ → E} {a b r : ℝ}

def Along (F : E → E) (T : ℝ → ℝ) (f : ℝ → E) :=
  ∀ t ≥ 0, ∃ d > 0, HasDerivAt T d t ∧ HasDerivAt f (d • F (f t)) t

def atTime (T : ℝ → ℝ) := Function.invFunOn T (Ici 0)

theorem inverse_cont {s : Set ℝ} (strict : StrictMonoOn T (Ici 0))
    (right : ∀ ⦃y⦄, y ∈ s → 0 ≤ atTime T y ∧ T (atTime T y) = y) :
    ContinuousOn (atTime T) s := by
  intro r hr
  obtain ⟨ht,he⟩ := right hr
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : 0 ≤ x
    · have hw : T x < r := he ▸ strict h ht hx
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)] with y hy hu
      exact (strict.lt_iff_lt h (right hy).1).mp (hu.trans_eq (right hy).2.symm)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (lt_of_not_ge h).trans_le (right hy).1
  intro x hx
  have h := ht.trans hx.le
  have hw : r < T x := he ▸ strict ht h hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw)] with y hy hu
  exact (strict.lt_iff_lt (right hy).1 h).mp ((right hy).2.trans_lt hu)

namespace Along
variable (p : Along F T f)
include p

theorem continuous : ContinuousOn T (Ici 0) := by
  intro t ht
  obtain ⟨_,_,h,_⟩ := p t ht
  exact h.continuousAt.continuousWithinAt

theorem strict : StrictMonoOn T (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) p.continuous fun t ht => ?_
  obtain ⟨d,hd,h,_⟩ := p t (interior_subset ht)
  exact h.deriv.symm ▸ hd

theorem left (ha : 0 ≤ a) : atTime T (T a) = a :=
  p.strict.injOn.leftInvOn_invFunOn ha

theorem right (ha : 0 ≤ a) (hr : r ∈ Icc (T 0) (T a)) :
    0 ≤ atTime T r ∧ T (atTime T r) = r := by
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc ha (p.continuous.mono Icc_subset_Ici_self) hr
  exact Function.invFunOn_pos (s := Ici (0:ℝ)) ⟨v,hv.1,he⟩

theorem inverse (ha : 0 ≤ a) (hr : r ∈ Icc (T 0) (T a)) :
    ContinuousWithinAt (atTime T) (Icc (T 0) (T a)) r :=
  inverse_cont p.strict (fun _ h => p.right ha h) _ hr

theorem solve (ha : 0 ≤ a) (hr : r ∈ Icc (T 0) (T a)) :
    HasDerivWithinAt (f ∘ atTime T) (F (f (atTime T r))) (Icc (T 0) (T a)) r := by
  obtain ⟨d,hd,hT,hf⟩ := p _ (p.right ha hr).1
  have hc : Tendsto (atTime T) (𝓝[Icc (T 0) (T a)] r) (𝓝[univ] atTime T r) := by
    rw [nhdsWithin_univ]
    exact p.inverse ha hr
  have hi : HasDerivWithinAt (atTime T) d⁻¹ (Icc (T 0) (T a)) r :=
    (hT.hasFDerivAt_equiv hd.ne').hasFDerivWithinAt.of_local_left_inverse hc hr
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ h => (p.right ha h).2)
  simpa only [inv_smul_smul₀ hd.ne'] using hf.scomp_hasDerivWithinAt r hi

end Along

theorem Along.unique (hF : ContDiff ℝ 1 F) (p : Along F T f) (q : Along F U g)
    (h₀ : f 0 = g 0) (hc : T 0 = U 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : T a = U b) :
    f a = g b := by
  have hf := fun r (hr : r ∈ Icc (T 0) (T a)) => p.solve ha hr
  have hg := fun r (hr : r ∈ Icc (U 0) (U b)) => q.solve hb hr
  rw [← hc,← he] at hg
  have cf : ContinuousOn (f ∘ atTime T) (Icc (T 0) (T a)) :=
    fun r hr => (hf r hr).continuousWithinAt
  have cg : ContinuousOn (g ∘ atTime U) (Icc (T 0) (T a)) :=
    fun r hr => (hg r hr).continuousWithinAt
  have hk := (isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨K,hK⟩ := hF.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  have hi : (f ∘ atTime T) (T 0) = (g ∘ atTime U) (T 0) := by
    rw [Function.comp_apply,Function.comp_apply,p.left le_rfl,hc,q.left le_rfl,h₀]
  have hl (r : ℝ) (hr : r ∈ Ico (T 0) (T a)) : Icc (T 0) (T a) ∈ 𝓝[≥] r :=
    mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc_left hr.1)
  have hu := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => (f ∘ atTime T) '' Icc (T 0) (T a) ∪ (g ∘ atTime U) '' Icc (T 0) (T a))
    (fun _ _ => hK) cf
    (fun r h => (hf r (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin (hl r h))
    (fun _ h => .inl (mem_image_of_mem _ (Ico_subset_Icc_self h))) cg
    (fun r h => (hg r (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin (hl r h))
    (fun _ h => .inr (mem_image_of_mem _ (Ico_subset_Icc_self h))) hi
  have hv := hu (right_mem_Icc.mpr (p.strict.monotoneOn (mem_Ici.mpr le_rfl) ha ha))
  rw [Function.comp_apply,Function.comp_apply,p.left ha,he,q.left hb] at hv
  exact hv

end
end Tidal.Motion
