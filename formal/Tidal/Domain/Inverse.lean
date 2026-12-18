import Tidal.Domain.Signal

open Set Filter Topology Real
namespace Tidal.Domain
noncomputable section
open Turn Tidal.Frame Tidal.Data
open scoped Classical ContDiff

/-! Extend area time to the left by its tangent. Its inverse is
differentiable also at the initial section, as needed for closed
signal segments. -/

variable {o : Orbit} {t : ℝ}

def extension (o : Orbit) (t : ℝ) :=
  if o.a ≤ t then o.T t else o.T o.a + o.n o.a*(t-o.a)

theorem extended (ht : o.a ≤ t) : extension o t = o.T t := if_pos ht

theorem line (ht : t ≤ o.a) :
    extension o t = o.T o.a + o.n o.a*(t-o.a) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [extension]
  exact if_neg ht.not_ge

theorem derivative (o : Orbit) (t : ℝ) :
    HasDerivAt (extension o) (o.n (max o.a t)) t := by
  have ha : HasDerivAt (fun s => o.T o.a + o.n o.a*(s-o.a)) (o.n o.a) t := by
    simpa using (((hasDerivAt_id' t).sub_const o.a).const_mul (o.n o.a)).const_add (o.T o.a)
  rcases lt_trichotomy t o.a with ht | rfl | ht
  · rw [max_eq_left ht.le]
    exact ha.congr_of_eventuallyEq ((gt_mem_nhds ht).mono fun _ h => line (le_of_lt h))
  · rw [max_self]
    have hl : HasDerivWithinAt (extension o) (o.n o.a) (Iic o.a) o.a :=
      ha.hasDerivWithinAt.congr (fun _ hs => line hs) (line le_rfl)
    have hr : HasDerivWithinAt (extension o) (o.n o.a) (Ici o.a) o.a :=
      (o.dT le_rfl).hasDerivWithinAt.congr (fun _ hs => extended hs) (extended le_rfl)
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  rw [max_eq_right ht.le]
  exact (o.dT ht.le).congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun _ h => extended (le_of_lt h))

theorem invertible (o : Orbit) : ∃ f : ℝ ≃o ℝ, ∀ t, o.a ≤ t →
    f (o.T t) = t ∧ HasDerivAt f (o.n t)⁻¹ (o.T t) := by
  have hm : StrictMono (extension o) := strictMono_of_deriv_pos fun t => by
    rw [(derivative o t).deriv]
    exact o.npos (le_max_left ..)
  have hs : Function.Surjective (extension o) := by
    intro T
    rcases le_total (o.T o.a) T with ht | ht
    · obtain ⟨s,hs,he⟩ := covers o ht
      exact ⟨s,(extended hs).trans he⟩
    have hn := o.npos (le_refl o.a)
    refine ⟨o.a+(T-o.T o.a)/o.n o.a,?_⟩
    rw [line (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hn.le))]
    field_simp
    ring
  let e := hm.orderIsoOfSurjective _ hs
  refine ⟨e.symm,fun t ht => ?_⟩
  have he : e.symm (o.T t) = t := (congrArg e.symm (extended ht).symm).trans (e.symm_apply_apply _)
  refine ⟨he,HasDerivAt.of_local_left_inverse (e.symm.continuous.continuousAt)
    (f := extension o) ?_ (o.npos ht).ne' (Eventually.of_forall e.apply_symm_apply)⟩
  rw [he]
  simpa only [max_eq_right ht] using derivative o t

end
end Tidal.Domain
