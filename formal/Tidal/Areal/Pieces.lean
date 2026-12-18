import Tidal.Areal.Forward

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical

/-! Splitting a transversal into countably many measurable pieces
on which back-projection is one-to-one. -/

variable {f : Screen → Screen} {S : Set Screen} {u : Screen} {D : Block}

theorem locally (hd : HasStrictFDerivAt f D u) (hn : D.det ≠ 0) :
    ∃ U, IsOpen U ∧ u ∈ U ∧ InjOn f U := by
  have hu : IsUnit (LinearMap.det D.toLinearMap) := isUnit_iff_ne_zero.mpr hn
  let e := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have eq : (e : Block) = D := ContinuousLinearMap.ext (LinearMap.equivOfIsUnitDet_apply hu)
  have h : HasStrictFDerivAt f (e : Block) u := eq.symm ▸ hd
  let g := h.localInverse f e u
  obtain ⟨U,hs,ho,hu⟩ := mem_nhds_iff.mp (show {v | g (f v) = v} ∈ 𝓝 u from
    h.eventually_left_inverse)
  exact ⟨U,ho,hu,(show LeftInvOn g f U from fun _ hv => hs hv).injOn⟩

def Split (f : Screen → Screen) (S : Set Screen) (U : ℕ → Set Screen) :=
  (⋃ i, U i) = S ∧ Pairwise (Function.onFun Disjoint U) ∧
    ∀ i, MeasurableSet (U i) ∧ InjOn f (U i)

theorem pieces (hS : MeasurableSet S)
    (h : ∀ u ∈ S, ∃ D : Block, HasStrictFDerivAt f D u ∧ D.det ≠ 0) :
    ∃ U, Split f S U := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨fun _ => ∅,by simp [Split,Pairwise]⟩
  have : Nonempty S := hne.to_subtype
  have hU (u : S) : ∃ U, IsOpen U ∧ u.val ∈ U ∧ InjOn f U := by
    obtain ⟨_,hd,hn⟩ := h _ u.property
    exact locally hd hn
  choose U ho hu hi using hU
  obtain ⟨q,hq⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover U ho
    (fun u hx => mem_iUnion.mpr ⟨⟨u,hx⟩,hu _⟩)
  let V := fun i => S ∩ U (q i)
  have hv (i) : MeasurableSet (V i) := hS.inter (ho _).measurableSet
  refine ⟨disjointed V,?_,disjoint_disjointed _,fun i =>
    ⟨MeasurableSet.disjointed hv i,(hi (q i)).mono ((disjointed_subset V i).trans inter_subset_right)⟩⟩
  rw [iUnion_disjointed]
  exact subset_antisymm (iUnion_subset fun i => inter_subset_left)
    (fun u h => mem_iUnion.mpr ((mem_iUnion.mp (hq h)).imp fun _ h' => ⟨h,h'⟩))

end
end Tidal.Areal
