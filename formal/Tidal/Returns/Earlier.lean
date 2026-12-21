import Tidal.Returns.Enclosure

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Flux

theorem reverse (hf : ODE.Arc (-field) x t f) (ht : 0 ≤ t) :
    flow t (f t) = x := by
  have hu : ODE.Arc field (f t) t (fun u => f (t-u)) := by
    refine ⟨by simp,fun u hu => ?_⟩
    apply ((hf.trace (t-u) ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩).scomp u
      ((hasDerivAt_id' u).const_sub t)).congr_deriv
    simp
  exact (((arc (f t) t).unique hu smooth) (right_mem_Icc.mpr ht)).trans
    (by simp [hf.init])

theorem reach (x : State) (B : ℝ) : ∃ y : State, ∃ t ≥ 0, flow t y = x ∧ y 0 ≤ B := by
  by_contra! h
  obtain ⟨δ,hδ,hd⟩ := ODE.uniform_step (F := -field) (smooth.neg)
    (isCompact_closedBall x (radius x B))
  have ha (m : ℕ) : ∃ y, flow (m*δ) y = x := by
    induction m with
    | zero => exact ⟨x,by simp⟩
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih
      have hm : 0 ≤ (m:ℝ)*δ := by positivity
      have he := enclosure (arc y _) hm (h y _ hm hy).le
      simp only [hy] at he
      obtain ⟨f,hf⟩ := hd y he
      exact ⟨f δ,by rw [Nat.cast_succ,add_mul,one_mul,flow_add _ hm hδ.le,reverse hf hδ.le,hy]⟩
  have hn : 0 < n x := exp_pos _
  obtain ⟨m,hm⟩ := exists_nat_gt ((x 0-B)/(n x*δ))
  obtain ⟨y,hy⟩ := ha m
  have ht : 0 ≤ (m:ℝ)*δ := by positivity
  have hh := (segment (arc y _) ht).2.2.2
  simp only [hy] at hh
  linarith only [(div_lt_iff₀ (by positivity : 0 < n x*δ)).mp hm,h y _ ht hy,hh]

theorem earlier (hb : B ≤ x 0) (ha : Active x) :
    ∃ y : State, y 0 = B ∧ Active y ∧ ∃ t ≥ 0, flow t y = x := by
  obtain ⟨y,t,ht,he,hy⟩ := reach x B
  have hc : ContinuousOn (fun u => flow u y 0) (Icc 0 t) :=
    (continuous_apply 0).comp_continuousOn (arc y t).cont
  obtain ⟨u,hu,hb'⟩ := intermediate_value_Icc ht hc (show B ∈ Icc (flow 0 y 0) (flow t y 0)
    by rwa [flow_zero,he,mem_Icc,and_iff_right hy])
  have hd := sub_nonneg.mpr hu.2
  have hs : flow (t-u) (flow u y) = x := by rw [← flow_add _ hd hu.1,sub_add_cancel,he]
  refine ⟨_,hb',?_,_,hd,hs⟩
  have hv := (segment (arc (flow u y) _) hd).1
  rw [hs] at hv
  exact lt_of_lt_of_le ha hv

theorem origin (hb : B ≤ x 0) (ha : Active x) :
    ∃ w : Orbit, w.a = 0 ∧ w.T 0 = B ∧ ∃ t ≥ 0, chart w t = x := by
  obtain ⟨y,he,ha,t,ht,hy⟩ := earlier hb ha
  obtain ⟨w,hw,hc⟩ := exists_orbit ha
  exact ⟨w,hw,(congrFun hc 0).trans he,_,ht,(path hw hc ht).symm.trans hy⟩

end
end Tidal.Returns
