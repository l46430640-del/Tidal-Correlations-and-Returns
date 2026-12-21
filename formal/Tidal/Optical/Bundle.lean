import Tidal.Optical.Uniform
import Tidal.Liouville.Inverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

open MeasureTheory
variable {F : Space → Space} {j : Plane → Plane → Plane} {g : Plane → ℝ → ℝ}

/-- The two cyclic translations and the change from mechanical to
canonical momentum are triangular and preserve volume separately. -/
structure Bundle (F : Space → Space) (j : Plane → Plane → Plane) (g : Plane → ℝ → ℝ) : Prop where
  continuous : Continuous F
  gauge : Continuous (Function.uncurry g)
  shape : ∀ z, F z = (adjust g (z.1.1,j z.1.1 z.1.2),z.2 + (F (z.1,0)).2)

def fiber (j : Plane → Plane → Plane) (z : Launch) := (z.1,j z.1 z.2)

namespace Bundle
variable (b : Bundle F j g)
include b

theorem joint : Continuous (fiber j) := by
  have hh := b.continuous.comp (continuous_id.prodMk (continuous_const (y := (0:Plane))))
  apply ((adjust_continuous (g := -g) b.gauge.neg).comp hh.fst).congr
  intro z
  change adjust (-g) (F (z,0)).1 = _
  rw [b.shape]
  exact reverse_adjust g (fiber j z)

theorem decompose :
    ∃ e : Space ≃ₜ Space, ∃ r : Launch ≃ₜ Launch,
      MeasurePreserving e volume volume ∧ MeasurePreserving r volume volume ∧
      F = Prod.map (r ∘ fiber j) id ∘ e := by
  obtain ⟨e,he,ha⟩ := slide_homeo
    (b.continuous.comp (continuous_id.prodMk (continuous_const (y := (0:Plane))))).snd
  obtain ⟨r,hr,hb⟩ := adjust_homeo b.gauge
  refine ⟨e,r,ha,hb,?_⟩
  rw [he,hr]
  exact funext b.shape

theorem volume_preserving (hv : ∀ m, MeasurePreserving (j m) volume volume) :
    MeasurePreserving F volume volume := by
  obtain ⟨e,r,he,hr,eq⟩ := b.decompose
  have hh : MeasurePreserving (fiber j) volume volume :=
    (MeasurePreserving.id (volume : Measure Plane)).skew_product
      (g := j) b.joint.snd.measurable (.of_forall fun m => (hv m).map_eq)
  rw [eq]
  exact ((hr.comp hh).prod (MeasurePreserving.id (volume : Measure Plane))).comp he

theorem onto (hj : ∀ m, Function.Surjective (j m)) : Function.Surjective F := by
  obtain ⟨e,r,_,_,eq⟩ := b.decompose
  have hh : Function.Surjective (fiber j) := by
    rintro ⟨m,q⟩
    obtain ⟨p,rfl⟩ := hj m q
    exact ⟨(m,p),rfl⟩
  rw [eq]
  rintro ⟨z,w⟩
  obtain ⟨p,hp⟩ := (r.surjective.comp hh) z
  exact ⟨e.symm (p,w),by rw [Function.comp_apply,Homeomorph.apply_symm_apply]; exact Prod.ext hp rfl⟩

theorem homeo (hj : ∀ m, ∃ r : Plane ≃ₜ Plane, (r : Plane → Plane) = j m) :
    ∃ e : Space ≃ₜ Space, (e : Space → Space) = F := by
  choose k hk using hj
  have hc := inverse_continuous k (b.joint.snd.congr fun z => (congrFun (hk z.1) z.2).symm)
  let u := fun z : Launch => (z.1,(k z.1).symm z.2)
  have h₁ : Function.LeftInverse u (fiber j) := by
    intro z; unfold u fiber; simp only [← hk,Homeomorph.symm_apply_apply]
  have h₂ : Function.RightInverse u (fiber j) := by
    intro z; unfold u fiber; simp only [← hk,Homeomorph.apply_symm_apply]
  let a : Launch ≃ₜ Launch := ⟨⟨fiber j,u,h₁,h₂⟩,b.joint,continuous_fst.prodMk hc⟩
  obtain ⟨e,r,_,_,eq⟩ := b.decompose
  exact ⟨e.trans ((a.trans r).prodCongr (Homeomorph.refl Plane)),eq.symm⟩

end Bundle

end
end Tidal.Optical
