import Tidal.Scattering.Translations

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

/-! The conversion from mechanical to canonical transverse
momentum is a shear. The two cyclic translations are applied before
advancing the other four variables. -/

abbrev Space := Launch × Plane

def kick (g : Plane → ℝ → ℝ) (m p : Plane) : Plane :=
  MeasurableEquiv.finTwoArrow.symm (p 0,p 1+g m (p 0))

def adjust (g : Plane → ℝ → ℝ) (z : Launch) := (z.1,kick g z.1 z.2)

variable {g : Plane → ℝ → ℝ}

theorem adjust_continuous (h : Continuous (Function.uncurry g)) : Continuous (adjust g) := by
  refine continuous_fst.prodMk (continuous_pi fun i => ?_)
  have hu : Continuous fun z : Launch => g z.1 (z.2 0) :=
    h.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
  fin_cases i
  · change Continuous (fun z : Launch => z.2 0)
    fun_prop
  change Continuous (fun z : Launch => z.2 1+g z.1 (z.2 0))
  exact ((continuous_apply 1).comp continuous_snd).add hu

theorem reverse_adjust (g : Plane → ℝ → ℝ) : Function.LeftInverse (adjust (-g)) (adjust g) := by
  intro z
  refine Prod.ext rfl ?_
  ext i
  fin_cases i
  · rfl
  change z.2 1+g z.1 (z.2 0)+ -g z.1 (z.2 0) = z.2 1
  simp

theorem adjust_homeo (h : Continuous (Function.uncurry g)) :
    ∃ e : Launch ≃ₜ Launch, (e : Launch → Launch) = adjust g ∧ MeasurePreserving e volume volume := by
  have hh : Function.RightInverse (adjust (-g)) (adjust g) := by
    simpa only [neg_neg] using! reverse_adjust (-g)
  have hc := adjust_continuous h
  refine ⟨⟨⟨_,_,reverse_adjust g,hh⟩,hc,adjust_continuous (g := -g) h.neg⟩,rfl,?_⟩
  apply (MeasurePreserving.id (volume : Measure Plane)).skew_product
    (g := kick g) hc.snd.measurable
  refine .of_forall fun m => ?_
  have hm : Continuous (g m) := h.comp (continuous_const.prodMk continuous_id)
  have ht := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y => y+g m x) (continuous_snd.add (hm.comp continuous_fst)).measurable
    (.of_forall fun x => (measurePreserving_add_right volume (g m x)).map_eq)
  have he := volume_preserving_finTwoArrow ℝ
  exact ((he.symm _).comp (ht.comp he)).map_eq

def slide (f : Launch → Plane) (z : Space) : Space := (z.1,z.2+f z.1)

theorem slide_homeo {f : Launch → Plane} (h : Continuous f) :
    ∃ e : Space ≃ₜ Space, (e : Space → Space) = slide f ∧ MeasurePreserving e volume volume := by
  have hh : Function.LeftInverse (slide (-f)) (slide f) := by intro z; simp [slide]
  have hr : Function.RightInverse (slide (-f)) (slide f) := by intro z; simp [slide]
  have hc : Continuous (slide f) := continuous_fst.prodMk (continuous_snd.add (h.comp continuous_fst))
  refine ⟨⟨⟨_,_,hh,hr⟩,hc,continuous_fst.prodMk (continuous_snd.add (h.neg.comp continuous_fst))⟩,
    rfl,?_⟩
  exact (MeasurePreserving.id (volume : Measure Launch)).skew_product (g := fun z p => p+f z)
    hc.snd.measurable (.of_forall fun z => (measurePreserving_add_right volume (f z)).map_eq)

end
end Tidal.Scattering
