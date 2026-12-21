import Tidal.Transport.Uniform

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

def inverse (s : Model) (T : ℝ) := Function.invFun (flow s T)
def back (s : Model) := Function.invFun (finish s)

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h

theorem finite_homeo (hT : s.A ≤ T) :
    ∃ e : Space ≃ₜ Space, (e : Space → Space) = flow s T ∧
      (e.symm : Space → Space) = inverse s T ∧
      ∀ z, ContDiffAt ℝ ∞ e z ∧ ContDiffAt ℝ ∞ e.symm (e z) := by
  obtain ⟨m,hm,_⟩ := Optical.homeomorphism h.zero (h.nonneg T) r.offset
  let e := (chart s r).trans (m.trans (chart s r).symm)
  have he : (e : Space → Space) = flow s T := by
    ext z : 1
    change decode s r (m (encode s r z)) = _
    rw [hm,h.formula hT]
  refine ⟨e,he,?_,fun z => ?_⟩
  · rw [inverse,← he]
    exact funext fun y => e.injective ((e.apply_symm_apply y).trans
      (Function.invFun_eq (e.surjective y)).symm)
  have hn : Exact Optical.form e (fun y => age s y T) z := by rw [he]; exact h.finite hT z
  exact ⟨hn.smooth,hn.inverse Optical.full⟩

theorem inverse_right (hT : s.A ≤ T) (z : Space) :
    flow s T (inverse s T z) = z := by
  obtain ⟨e,he,hh,_⟩ := h.finite_homeo hT
  rw [← he,← hh,Homeomorph.apply_symm_apply]

include hw

theorem inverse_on {K : Set Space} (ho : IsOpen U) {f : Space → Space}
    (hc : ContinuousOn f U) (he : LeftInvOn f (finish s) (finish s ⁻¹' U))
    (hk : IsCompact K) (hs : K ⊆ U) :
    TendstoUniformlyOn (inverse s) f atTop K := by
  obtain ⟨B,D,hD,hd,hb⟩ := compact_strip s hk
  let V := {z : Space | |z.1.1 0| ≤ B ∧ |z.1.1 1| *D ≤ B}
  have hu := h.uniform hw (show Strip s B V from ⟨D,hD,hd,fun _ hz => hz⟩)
  obtain ⟨d,hd',hv⟩ := hk.exists_cthickening_subset_open ho hs
  have hf := hk.cthickening.uniformContinuousOn_of_continuous (hc.mono hv)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hi⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
  filter_upwards [eventually_ge_atTop s.A,Metric.tendstoUniformlyOn_iff.mp hu _
    (lt_min hδ hd')] with T hT hu z hz
  have hr := h.inverse_right hT z
  have ha : flow s T (inverse s T z) ∈ V := hr.symm ▸ hb z hz
  have ht := hu (inverse s T z) ha
  rw [hr] at ht
  have hl := mem_cthickening_of_dist_le _ _ d K hz (lt_min_iff.mp ht).2.le
  have hh := hi z (self_subset_cthickening _ hz) _ hl (by
    rw [dist_comm]; exact (lt_min_iff.mp ht).1)
  rwa [he (show inverse s T z ∈ finish s ⁻¹' U from hv hl)] at hh

theorem inverse_regular (g : FinalGauge r.o r.offset) (hk : IsCompact U)
    (hs : U ⊆ regular s r g) :
    TendstoUniformlyOn (inverse s) (back s) atTop U := by
  obtain ⟨_,_,_,_,f,hf,hl,_⟩ := h.diffeo hw g
  have he : EqOn (back s) f (regular s r g) := by
    intro z hz
    have hi : finish s (back s z) = z := Function.invFun_eq (h.onto hw z)
    have ht := hl (show back s z ∈ finish s ⁻¹' regular s r g by rw [mem_preimage,hi]; exact hz)
    rw [hi] at ht
    exact ht.symm
  exact h.inverse_on hw (regular_open ..) (hf.continuousOn.congr he)
    (fun _ hz => (he hz).trans (hl hz)) hk hs

end Radial

end
end Tidal.Transport
