import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open scoped ContDiff Classical
variable {K E F G : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E]
  [NormedAddCommGroup F]
  [NormedAddCommGroup G]
  {U : Set E} {f : E → F} {x : C(K,E)}


theorem tube {P : E → K → Prop} {a : E}
    (h : ∀ t, ∀ᶠ y : E × K in 𝓝 (a,t), P y.1 y.2) :
    ∀ᶠ b in 𝓝 a, ∀ t, P b t := by
  have hv : {a} ×ˢ (univ : Set K) ⊆ interior {y : E × K | P y.1 y.2} := by
    rintro ⟨b,t⟩ ⟨hb,_⟩
    rw [mem_singleton_iff] at hb
    change b = a at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (h t)
  obtain ⟨u,v,hu,_,ha,hv,hh⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hv
  filter_upwards [hu.mem_nhds (ha (mem_singleton a))] with b hb t
  change (b,t) ∈ {y : E × K | P y.1 y.2}
  exact interior_subset (hh (show (b,t) ∈ u ×ˢ v from ⟨hb,hv (mem_univ _)⟩))

def paths (K : Type) [TopologicalSpace K] (U : Set E) := {x : C(K,E) | ∀ t, x t ∈ U}

theorem open_paths (hu : IsOpen U) : IsOpen (paths K U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  refine tube (P := fun (y : C(K,E)) t => y t ∈ U) fun t => ?_
  exact continuous_eval.continuousAt (hu.mem_nhds (hx t))

def lift (f : E → F) (x : C(K,E)) : C(K,F) :=
  if h : Continuous (f ∘ x) then ⟨_,h⟩ else 0

omit [CompactSpace K] in
theorem lift_apply (hf : ContinuousOn f U) (hx : x ∈ paths K U) (t : K) :
    lift f x t = f (x t) := by
  have hh : Continuous (f ∘ x) := hf.comp_continuous x.continuous hx
  rw [lift,dif_pos hh]; rfl

theorem lift_cont (hu : IsOpen U) (hf : ContinuousOn f U) :
    ContinuousOn (lift (K := K) f) (paths K U) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ y in 𝓝 x, ∀ t, dist (f (y t)) (f (x t)) < ε/2 := by
    refine tube fun t => ?_
    have he : ContinuousAt (fun z : C(K,E) × K => f (z.1 z.2)) (x,t) :=
      (hf.continuousAt (hu.mem_nhds (hx t))).comp (x := (x,t))
        (f := fun z : C(K,E) × K => z.1 z.2) continuous_eval.continuousAt
    have h₀ : ContinuousAt (fun z : C(K,E) × K => f (x z.2)) (x,t) :=
      (hf.continuousAt (hu.mem_nhds (hx t))).comp (x := (x,t))
        (f := fun z : C(K,E) × K => x z.2) (x.continuous.comp continuous_snd).continuousAt
    exact (he.dist h₀).eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [hh,(open_paths hu).mem_nhds hx] with y hy hz
  rw [dist_eq_norm_sub]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t => ?_)
    (half_lt_self hε)
  rw [ContinuousMap.sub_apply,lift_apply hf hz,lift_apply hf hx,← dist_eq_norm_sub]
  exact (hy t).le

end
end Tidal.Volterra
