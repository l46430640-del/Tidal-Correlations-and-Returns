import Tidal.Torus.Horizontal

open Set Filter Topology Real
namespace Tidal.Torus
noncomputable section
open Tidal.Frame Tidal.Weaver Tidal.Vacuum
open scoped Classical ContDiff

/-! The two closed arcs as subsets of the angular quotient. -/

open Data MeasureTheory
local instance : Fact (0 < L) := ⟨Weaver.pos⟩

variable {δ d : ℝ}

theorem injective : InjOn base (Ioc 0 (0+L)) :=
  fun _ hx _ hy => (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx hy).mp

theorem inside (h : Arcs δ d) : first d ∪ second d ⊆ Ioc 0 (0+L) := by
  rw [zero_add]
  exact h.inside.trans Ioo_subset_Ioc_self

theorem embedding {a b : ℝ} (h : Icc a b ⊆ Ioc 0 (0+L)) :
    IsClosedEmbedding (fun x : Icc a b => base x) := by
  apply (circles.1.isLocalHomeomorph.continuous.comp continuous_subtype_val).isClosedEmbedding
  intro x y e
  exact Subtype.ext (injective (h x.2) (h y.2) e)

theorem embedded (h : Arcs δ d) :
    d < π-d ∧ π+d < 2*π-d ∧
    IsClosedEmbedding (fun x : first d => base x) ∧
    IsClosedEmbedding (fun x : second d => base x) ∧
    Disjoint (base '' first d) (base '' second d) := by
  refine ⟨by linarith [h.short], by linarith [h.short],
    embedding (subset_union_left.trans (inside h)),
    embedding (subset_union_right.trans (inside h)),disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have e := injective (inside h (.inr hy)) (inside h (.inl hx)) eq
  exact disjoint_left.mp h.disjoint hx (e ▸ hy)

theorem image_measure {E : Set ℝ} (hc : IsCompact E) (h : E ⊆ Ioc 0 (0+L)) :
    volume.real (base '' E) = volume.real E := by
  have hm := (hc.image circles.1.isLocalHomeomorph.continuous).measurableSet
  have eq : base ⁻¹' (base '' E) ∩ Ioc 0 (0+L) = E := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,e⟩,hx⟩
      exact injective (h hy) hx e ▸ hy
    exact fun hx => ⟨⟨x,hx,rfl⟩,h hx⟩
  exact congrArg ENNReal.toReal ((AddCircle.add_projection_respects_measure L 0 hm).trans
    (congrArg volume eq))

theorem cover {u : Flux.Base} {c : ℝ} {g : Weaver.Metric} (s : Cylinder g)
    (hm : ∀ x, ∀ v : Frame.Vector, v.o = 0 →
      eval g (Data.area u,x) v = Data.basis u c x v) (h : Arcs δ d) :
    let m := length s (Data.area_pos u)
    (1-δ)*m univ < m (base '' first d ∪ base '' second d) := by
  have hu : volume.real (univ : Set Angle) = volume.real (Icc 0 (2*π)) := by
    rw [measureReal_def,AddCircle.measure_univ,ENNReal.toReal_ofReal Weaver.pos.le,
      volume_real_Icc,sub_zero,max_eq_left (by positivity)]
    rfl
  dsimp only
  rw [← image_union,initial s hm,initial s hm,hu,← mul_assoc,
    image_measure (E := first d ∪ second d) (isCompact_Icc.union isCompact_Icc) (inside h)]
  exact h.length u

end
end Tidal.Torus
