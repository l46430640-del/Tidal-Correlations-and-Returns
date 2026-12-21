import Tidal.Returns.Approach
import Tidal.Transits.Uniform
import Tidal.Replica.Triple

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Paths
variable {γ : Route} {R : ℝ → ℝ} {J D : Set ℝ}

open Passage Shadow
variable {w : Train} {i : ℕ} {d q δ j k : ℝ} {ψ : ℝ → ℝ}

theorem copy (h : Represents r s.g) (ht : r.o.a ≤ t) (x : ℝ) :
    Copy s r t x := h.copy ht (.of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩)

theorem speed_at (h : Represents r s.g) (ht : r.clock r.o.a ≤ T) (x : ℝ) :
    speed s (T,x) = velocity r T := by
  have he := matching (copy h (r.time_mem T) x)
  rwa [Reference.right ht] at he

theorem causal_segment (h : γ.Causal s a b) (hj : a ≤ j) (hk : k ≤ b) (ho : j ≤ k) :
    γ.Causal s j k := by
  have he : uIcc j k ⊆ uIcc a b := by
    rw [uIcc_of_le ho,uIcc_of_le h.order]
    exact Icc_subset_Icc hj hk
  exact ⟨ho,h.time.mono he,h.position.mono he,h.first.mono he,h.second.mono he,
    h.directed.mono fun _ ht hh => ht (Icc_subset_Icc hj hk hh)⟩

structure Projection (r : Reference) (γ : Route) (a b : ℝ) (ψ : ℝ → ℝ) : Prop where
  continuous : ContinuousOn ψ (Icc (γ.T a) (γ.T b))
  agrees : ∀ i ∈ Icc a b, ψ (γ.T i) = γ.x i
  motion : ∀ T ∈ Icc (γ.T a) (γ.T b), ∀ U ∈ Icc (γ.T a) (γ.T b), T ≤ U →
    |ψ U-ψ T| ≤ light r U - light r T

theorem projection (h : Represents r s.g) (hg : γ.Causal s a b)
    (ht : r.clock r.o.a ≤ γ.T a) : ∃ ψ, Projection r γ a b ψ := by
  obtain ⟨_,ψ,_,hc,hψ⟩ := hg.past.graph
  refine ⟨ψ,hc.cont.1,fun i hi => (hψ i hi).1,?_⟩
  intro T hT U hU hu
  rcases hu.eq_or_lt with he|he
  · simp [he]
  have hm := hg.time.continuousOn
  rw [uIcc_of_le hg.order] at hm
  obtain ⟨j,hj,rfl⟩ := intermediate_value_Icc hg.order hm hT
  obtain ⟨k,hk,rfl⟩ := intermediate_value_Icc hg.order hm hU
  have ho : j ≤ k := by
    by_contra! hv
    exact he.not_ge (hg.past.mono hk hj hv.le)
  rw [(hψ _ hj).1,(hψ _ hk).1]
  apply (causal_segment hg hj.1 hk.2 ho).optical
  exact fun _ hi => speed_at h (ht.trans (hg.past.mono (left_mem_Icc.mpr hg.order)
    (Icc_subset_Icc hj.1 hk.2 hi) (hj.1.trans hi.1))) _

end
end Tidal.Returns
