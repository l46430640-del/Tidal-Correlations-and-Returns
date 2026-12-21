import Tidal.Photon.Proper
import Tidal.Photon.Dynamics

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

/-- Surjectivity holds at the singular end, not just at regular slices. -/
theorem massive_onto (h : Travel o l) (c : ℝ) (u : unitInterval) (ha : a ≠ 0) (z : Space) :
    (u,a,z) ∈ range (observe o c l) := by
  let w := scale |a|⁻¹ z
  have hw : scale |a| w = z := (homothety (abs_ne_zero.mpr ha)).apply_symm_apply z
  rcases readings h 0 u with rfl | ⟨t,ht,hu,_⟩
  · obtain ⟨g⟩ := exists_gauge h.zero c
    obtain ⟨y,hy⟩ := h.onto g w
    obtain ⟨X,hx,he⟩ := represent h ha c y
    refine ⟨(1,⟨(a,X),subset_closure hx⟩),?_⟩
    change ((1:unitInterval),a,X 1) = _
    rw [landing h g he,hy,hw]
  obtain ⟨e,he,_⟩ := homeomorphism h.zero ht c
  obtain ⟨y,hy⟩ := e.surjective w
  obtain ⟨X,hx,hx'⟩ := represent h ha c y
  have hh := hx' t ht
  rw [atDial,Function.comp_apply,hu,Volterra.extend_eq] at hh
  rw [he] at hy
  refine ⟨(u,⟨(a,X),subset_closure hx⟩),?_⟩
  change (u,a,X u) = _
  rw [hh,show Optical.phase o c y t = w from hy,hw]

theorem realize (h : Travel o l) (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :
    ∃ X : Film, (a,X) ∈ tracks o c l ∧ X u = z := by
  have hh : (u,a,z) ∈ range (observe o c l) := by
    by_cases ha : a = 0
    case neg => exact massive_onto h c u ha z
    subst a
    have ht : Tendsto (fun b : ℝ => (u,b,z)) (𝓝[>] 0) (𝓝 (u,0,z)) :=
      tendsto_const_nhds.prodMk_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
    exact (proper h c).isClosed_range.mem_of_tendsto ht
      (by filter_upwards [self_mem_nhdsWithin] with b hb; exact massive_onto h c u (ne_of_gt hb) z)
  obtain ⟨⟨v,⟨⟨b,X⟩,hx⟩⟩,he⟩ := hh
  change (v,b,X v) = (u,a,z) at he
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  exact ⟨X,hx,rfl⟩

end
end Tidal.Photon
