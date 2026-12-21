import Tidal.Transport.Inverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

variable {B D L M : ℝ} {U : Set Space} {f : ℝ → ℝ}

def slice (M : Space → Space) (μ : Plane) (q : Plane) := (M ((μ,q),0)).1.2

theorem slice_continuous {M : Space → Space} (hc : Continuous M) (μ : Plane) :
    Continuous (slice M μ) :=
  (hc.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).fst.snd

theorem slice_homeo {M : Space → Space} {j : Plane → Plane → Plane}
    (he : ∀ z, (M z).1 = (z.1.1,j z.1.1 z.1.2) ∧ (M z).2 = z.2+(M (z.1,0)).2)
    {e : Space ≃ₜ Space} (hm : (e : Space → Space) = M) (μ : Plane) :
    ∃ f : Plane ≃ₜ Plane, (f : Plane → Plane) = j μ ∧
      (f.symm : Plane → Plane) = slice e.symm μ := by
  have hc : Continuous (j μ) :=
    (slice_continuous e.continuous μ).congr fun p => by
      rw [slice,hm,(he _).1]
  have hl : Function.LeftInverse (slice e.symm μ) (j μ) := by
    intro q
    let w : Space := ((μ,q),-(M ((μ,q),0)).2)
    have hw : e w = ((μ,j μ q),0) := by
      rw [hm]
      exact Prod.ext (he w).1 ((he w).2.trans (neg_add_cancel _))
    rw [slice,← hw,Homeomorph.symm_apply_apply]
  have hr : Function.RightInverse (slice e.symm μ) (j μ) := by
    intro q
    let v := e.symm ((μ,q),0)
    have hv : M v = ((μ,q),0) := by rw [← hm]; exact e.apply_symm_apply _
    have ht := (he v).1.symm
    rw [hv] at ht
    obtain ⟨hi,hj⟩ := Prod.mk.inj ht
    rw [hi] at hj
    exact hj
  exact ⟨⟨⟨j μ,_,hl,hr⟩,hc,slice_continuous e.symm.continuous μ⟩,rfl,rfl⟩

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem homeomorphism (hi : ∀ a, Function.Injective (endpoint r.o a)) :
    ∃ e : Space ≃ₜ Space, (e : Space → Space) = finish s ∧ (e.symm : Space → Space) = back s := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨m,hm,_⟩ := hw.homeo g hi
  let e := (chart s r).trans (m.trans (chart s r).symm)
  have he : (e : Space → Space) = finish s := by
    ext z : 1
    change decode s r (m (encode s r z)) = _
    rw [hm,h.formula_end hw g]
    rfl
  refine ⟨e,he,?_⟩
  rw [back,← he]
  exact funext fun y => e.injective ((e.apply_symm_apply y).trans
    (Function.invFun_eq (e.surjective y)).symm)

theorem backward (hi : ∀ a, Function.Injective (endpoint r.o a)) :
    TendstoLocallyUniformly (inverse s) (back s) atTop ∧
    ∀ μ, ∃ f : Plane ≃ₜ Plane, (f : Plane → Plane) = endPlane s μ ∧
      TendstoLocallyUniformly (fun T => slice (inverse s T) μ) f.symm atTop := by
  obtain ⟨e,he,hh⟩ := h.homeomorphism hw hi
  have hc : Continuous (back s) := hh ▸ e.symm.continuous
  have hl : Function.LeftInverse (back s) (finish s) := by
    rw [← he,← hh]
    exact e.left_inv
  have hu : TendstoLocallyUniformly (inverse s) (back s) atTop :=
    tendstoLocallyUniformly_iff_forall_isCompact.mpr fun _ hk =>
      h.inverse_on hw isOpen_univ hc.continuousOn (fun z _ => hl z) hk (subset_univ _)
  refine ⟨hu,fun μ => ?_⟩
  obtain ⟨f,hf,hg⟩ := slice_homeo (h.coordinates hw) he μ
  refine ⟨f,hf,?_⟩
  rw [hg,hh]
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hk
  have hv := tendstoLocallyUniformly_iff_forall_isCompact.mp hu _
    (hk.image (show Continuous (fun q : Plane => ((μ,q),(0:Plane))) by fun_prop))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv ε hε] with T hT q hq
  have hv := hT ((μ,q),0) ⟨q,hq,rfl⟩
  rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff] at hv
  exact hv.1.2

end Radial

end
end Tidal.Transport
