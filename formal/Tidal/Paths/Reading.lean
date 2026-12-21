import Tidal.Paths.Focusing

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

variable {s : Model} {γ : Route}
namespace Route


/-- A lifted world line on a terminal ray. The parameter need not
increase strictly with area time. -/
structure Runs (γ : Route) (s : Model) (a : ℝ) : Prop where
  unbounded : Tendsto γ.T atTop atTop
  past : ∀ b ≥ a, γ.Causal s a b

def mark (γ : Route) (a : ℝ) := Function.invFunOn γ.T (Ici a)
def label (γ : Route) (a t : ℝ) := γ.x (γ.mark a t)

theorem Runs.segment (h : γ.Runs s a) (hi : a ≤ i) (hj : i ≤ j) : γ.Causal s i j := by
  have ha := hi.trans hj
  have hv := h.past j ha
  have he : uIcc i j ⊆ uIcc a j := by
    rw [uIcc_of_le hj,uIcc_of_le ha]
    exact Icc_subset_Icc_left hi
  exact ⟨hj,hv.time.mono he,hv.position.mono he,hv.first.mono he,hv.second.mono he,
    hv.directed.mono fun _ ht hh => ht (Icc_subset_Icc_left hi hh)⟩

theorem Runs.mono (h : γ.Runs s a) : MonotoneOn γ.T (Ici a) :=
  fun _ hi _ _ hij => (h.segment hi hij).past.mono (left_mem_Icc.mpr hij)
    (right_mem_Icc.mpr hij) hij

theorem Runs.reaches (h : γ.Runs s a) (ht : γ.T a ≤ t) :
    a ≤ γ.mark a t ∧ γ.T (γ.mark a t) = t := by
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and
    (h.unbounded.eventually (eventually_ge_atTop t))).exists
  have hc := (h.past b hb).time.continuousOn
  rw [uIcc_of_le hb] at hc
  obtain ⟨i,hi,he⟩ := intermediate_value_Icc hb hc (show t ∈ _ from ⟨ht,hb'⟩)
  exact Function.invFunOn_pos (s := Ici a) ⟨i,hi.1,he⟩

theorem Runs.position (h : γ.Runs s a) (ht : a ≤ t) : γ.label a (γ.T t) = γ.x t := by
  obtain ⟨hi,he⟩ := h.reaches (h.mono self_mem_Ici ht ht)
  exact ((h.past _ (hi.trans (le_max_left _ t))).past.same
    ⟨hi,le_max_left ..⟩ ⟨ht,le_max_right ..⟩ he).1

theorem Runs.late (h : γ.Runs s a) : Tendsto (γ.mark a) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (γ.T a),eventually_gt_atTop (γ.T (max a b))]
    with t ht hb
  obtain ⟨hi,he⟩ := h.reaches ht
  by_contra! hl
  exact hb.not_ge (he.symm.trans_le (h.mono hi (le_max_left a b)
    (hl.le.trans (le_max_right ..))))

end Route

end
end Tidal.Paths
