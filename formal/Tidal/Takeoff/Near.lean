import Tidal.Takeoff.Pair
import Tidal.Takeoff.Radial
import Tidal.Takeoff.Ready

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Bounds
variable {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Scale α}
  {x : α → X} {y : α → Y} {K : Set X} {L : Set Y} {f : X → ℝ}

structure Near (s : Scale α) (x : α → X) (K : Set X) : Prop where
  compact : IsCompact K
  tends : Tendsto x s.l (𝓝ˢ K)

namespace Near

theorem of_mem (hK : IsCompact K) (hx : ∀ᶠ i in s.l, x i ∈ K) : Near s x K :=
  ⟨hK,fun _ hu => mem_map.mpr (hx.mono fun _ hi => mem_of_mem_nhds (nhds_le_nhdsSet hi hu))⟩

theorem point {v : X} (ht : Tendsto x s.l (𝓝 v)) : Near s x {v} :=
  ⟨isCompact_singleton,by rwa [nhdsSet_singleton]⟩

variable (h : Near s x K)
include h

theorem prod (hy : Near s y L) : Near s (fun i => (x i,y i)) (K ×ˢ L) :=
  ⟨h.compact.prod hy.compact,by
    rw [h.compact.nhdsSet_prod_eq hy.compact]
    exact h.tends.prodMk hy.tends⟩

theorem event {P : X → Prop} (hp : ∀ z ∈ K, ∀ᶠ v in 𝓝 z, P v) : ∀ᶠ i in s.l, P (x i) :=
  h.tends.eventually (eventually_nhdsSet_iff_forall.mpr hp)

theorem uniform (hf : ∀ z ∈ K, ContinuousAt f z) :
    ∃ C : ℝ, ∀ᶠ i in s.l, ‖f (x i)‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuousOn
    (show ContinuousOn f K from fun z hz => (hf z hz).continuousWithinAt)
  refine ⟨C+1,h.event (P := fun t => ‖f t‖ ≤ C+1) fun z hz => ?_⟩
  exact ((hf z hz).norm.eventually (gt_mem_nhds
    (lt_of_le_of_lt (hC z hz) (lt_add_one C)))).mono fun _ hv => le_of_lt hv

theorem bounded (hf : ∀ z ∈ K, ContinuousAt f z) :
    Bounds.Bounded s (fun i => f (x i)) := by
  obtain ⟨C,hC⟩ := h.uniform hf
  exact ⟨1,(hC.and ((s.grows one_pos).eventually (eventually_ge_atTop C))).mono
    fun _ hi => hi.1.trans hi.2⟩

theorem away (hf : ∀ z ∈ K, ContinuousAt f z) (hn : ∀ z ∈ K, f z ≠ 0) :
    Away s (fun i => f (x i)) := by
  have he : ∀ᶠ i in s.l, f (x i) ≠ 0 :=
    h.event fun z hz => (hf z hz).eventually_ne (hn z hz)
  obtain ⟨b,hb⟩ := h.bounded (f := fun z => (f z)⁻¹) fun z hz =>
    (hf z hz).inv₀ (hn z hz)
  refine ⟨-b,?_⟩
  filter_upwards [he,hb] with i hi hu
  rw [norm_inv] at hu
  rw [Scale.neg]
  exact inv_le_of_inv_le₀ (norm_pos_iff.mpr hi) hu

theorem limit {v : ℝ} (hf : ∀ z ∈ K, ContinuousAt f z) (hv : ∀ z ∈ K, f z = v) :
    Tendsto (fun i => f (x i)) s.l (𝓝 v) := by
  apply tendsto_def.mpr
  intro u hu
  exact h.event (P := fun z => f z ∈ u) fun z hz => (hf z hz).eventually
    (show ∀ᶠ t in 𝓝 (f z), t ∈ u by rw [hv z hz]; exact hu)

end Near

end
end Tidal.Takeoff
