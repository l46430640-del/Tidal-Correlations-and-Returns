import Tidal.Volterra.Primitive
import Tidal.Motion.Parameter

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Motion
open scoped Classical ContDiff
variable {σ r : ℝ → ℝ} {t u : ℝ}
  {E : Type} [NormedAddCommGroup E] {x : ℝ → E} {b : E}


structure Clock (σ r : ℝ → ℝ) : Prop where
  start : σ 0 = 0
  limit : Tendsto σ atTop (𝓝 1)
  positive : ∀ t ≥ 0, 0 < r t
  continuous : ContinuousOn r (Ici 0)
  speed : ∀ t ≥ 0, HasDerivAt σ (r t) t

namespace Clock
variable (h : Clock σ r)
include h

theorem regular : ContinuousOn σ (Ici 0) := fun t ht =>
  (h.speed t ht).continuousAt.continuousWithinAt

theorem strict : StrictMonoOn σ (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) h.regular fun t ht => ?_
  rw [(h.speed t (interior_subset ht)).deriv]
  exact h.positive t (interior_subset ht)

theorem range (ht : 0 ≤ t) : σ t ∈ Ico (0:ℝ) 1 := by
  have hl := h.strict.monotoneOn (Set.self_mem_Ici) (mem_Ici.mpr ht) ht
  rw [h.start] at hl
  refine ⟨hl,lt_of_not_ge fun hn => ?_⟩
  have hh : 1 < σ (t+1) := hn.trans_lt
    (h.strict (mem_Ici.mpr ht) (mem_Ici.mpr (by linarith)) (by linarith))
  obtain ⟨y,hy,he⟩ := ((eventually_ge_atTop (t+1)).and (h.limit.eventually_lt_const hh)).exists
  exact he.not_ge (h.strict.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hy)

theorem left (ht : 0 ≤ t) : atTime σ (σ t) = t := h.strict.injOn.leftInvOn_invFunOn ht

theorem right (hu : u ∈ Ico (0:ℝ) 1) :
    0 ≤ atTime σ u ∧ σ (atTime σ u) = u := by
  obtain ⟨y,hy,he⟩ := ((eventually_ge_atTop 0).and (h.limit.eventually_const_lt hu.2)).exists
  have hv : u ∈ Icc (σ 0) (σ y) := ⟨h.start.le.trans hu.1,he.le⟩
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hy (h.regular.mono Icc_subset_Ici_self) hv
  exact Function.invFunOn_pos (s := Ici (0:ℝ)) ⟨z,hz.1,hz'⟩

theorem inverse : ContinuousOn (atTime σ) (Ico (0:ℝ) 1) :=
  inverse_cont h.strict (fun _ hu => h.right hu)

theorem compactify (hx : ContinuousOn x (Ici 0)) (hb : Tendsto x atTop (𝓝 b)) :
    ∃ X : Trajectory E, X 1 = b ∧ ∀ t ≥ 0, extend X (σ t) = x t := by
  let f := fun s : unitInterval => if (s:ℝ) < 1 then x (atTime σ s) else b
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hs : (s:ℝ) < 1
    · have he : ∀ᶠ u : unitInterval in 𝓝 s, (u:ℝ) < 1 :=
        continuous_subtype_val.continuousAt (gt_mem_nhds hs)
      have ht : Tendsto (fun u : unitInterval => (u:ℝ)) (𝓝 s) (𝓝[Ico (0:ℝ) 1] s) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
          he.mono fun u hu => ⟨u.2.1,hu⟩⟩
      have hh := (hx.comp h.inverse (fun _ hr => (h.right hr).1)) s ⟨s.2.1,hs⟩
      exact (show ContinuousAt (fun u : unitInterval => x (atTime σ u)) s from
        (show Tendsto _ _ _ from hh).comp ht).congr
        (he.mono fun u hu => (if_pos hu).symm)
    have he := le_antisymm s.2.2 (le_of_not_gt hs)
    rw [ContinuousAt,show f s = b from if_neg hs]
    intro V hv
    obtain ⟨m,hm⟩ := eventually_atTop.mp (hb hv)
    let k := max 0 m
    have hk := le_max_left 0 m
    have hl : σ k < (s:ℝ) := (h.range hk).2.trans_eq he.symm
    change ∀ᶠ u in 𝓝 s, f u ∈ V
    filter_upwards [(continuous_subtype_val.tendsto s) (lt_mem_nhds hl)] with u hu
    unfold f
    split
    · rename_i hh
      have ht := h.right (show (u:ℝ) ∈ Ico (0:ℝ) 1 from ⟨u.2.1,hh⟩)
      apply hm
      refine (le_max_right 0 m).trans ((h.strict.le_iff_le ?_ ?_).mp ?_)
      · exact hk
      · exact ht.1
      exact (show σ k < (u:ℝ) from hu).le.trans_eq ht.2.symm
    exact mem_of_mem_nhds hv
  refine ⟨⟨f,hc⟩,by simp [f],fun t ht => ?_⟩
  have he := h.range ht
  refine (extend_eq (E := E) ⟨f,hc⟩ ⟨σ t,Ico_subset_Icc_self he⟩).trans ?_
  change f ⟨σ t,_⟩ = _
  unfold f
  rw [if_pos he.2,h.left ht]


theorem tendsto (Y : Trajectory E) : Tendsto (extend Y ∘ σ) atTop (𝓝 (Y 1)) := by
  have he : extend Y 1 = Y 1 := extend_eq Y 1
  exact he ▸ ((continuous_extend Y).tendsto 1).comp h.limit

theorem dense {X Y : Trajectory E}
    (he : ∀ t ≥ 0, extend X (σ t) = extend Y (σ t)) : X = Y := by
  ext u
  rcases u.2.2.eq_or_lt with hu|hu
  · have ht : u = 1 := Subtype.ext hu
    rw [ht]
    exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto X) (h.tendsto Y)
      ((eventually_ge_atTop 0).mono he)
  obtain ⟨ht,hσ⟩ := h.right (show (u:ℝ) ∈ Ico (0:ℝ) 1 from ⟨u.2.1,hu⟩)
  have hh := he _ ht
  rwa [hσ,extend_eq,extend_eq] at hh

end Clock

end
end Tidal.Volterra
