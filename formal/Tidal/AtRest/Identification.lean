import Tidal.AtRest.Labels

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
open Scattering (Space)
variable (h : Radial s r)
include h

def correction (h : Radial s r) : Label ≃ₜ Label where
  toFun y := (y.1,y.2-offset s (curve s r y.1))
  invFun y := (y.1,y.2+offset s (curve s r y.1))
  left_inv _ := Prod.ext rfl (sub_add_cancel ..)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right ..)
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub ((continuity h).comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add ((continuity h).comp continuous_fst))

theorem initial_embedding : IsClosedEmbedding (initial s r) := by
  have hh : IsClosedEmbedding (fun q : Plane => ((0:Plane),q)) := by
    refine ⟨isEmbedding_prodMkRight _,?_⟩
    rw [show Set.range (fun q : Plane => ((0:Plane),q)) = {p | p.1 = 0} by
      ext p; simp [Prod.ext_iff,eq_comm]]
    exact isClosed_eq continuous_fst continuous_const
  exact ((hh.comp (embedding h)).prodMap (Homeomorph.refl Plane).isClosedEmbedding).comp
    (correction h).isClosedEmbedding

theorem zero_section {w : Space} :
    w ∈ Set.range (initial s r) ↔ w.1.1 = 0 ∧ residual s w.1.1 w.1.2 = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨rfl,(specification h y.1).1⟩
  obtain ⟨⟨μ,q⟩,u⟩ := w
  rintro ⟨rfl,hq⟩
  obtain ⟨x,rfl⟩ := show q ∈ Set.range (curve s r) by rwa [range h]
  exact ⟨(x,u+offset s (curve s r x)),Prod.ext rfl (add_sub_cancel_right ..)⟩

theorem uniqueness (y : Label) (w : Space) :
    Tendsto (fun T => flow s T w) atTop (𝓝 (final y)) ↔ w = initial s r y := by
  refine ⟨fun ht => ?_,fun hw => hw.symm ▸ (uniform_forward h).tendsto_at y⟩
  have hm : w.1.1 = 0 := tendsto_nhds_unique tendsto_const_nhds ht.fst_nhds.fst_nhds
  have he : Tendsto (kinetic s w.1.1 w.1.2) atTop (𝓝 0) := by
    apply (tendsto_pi_nhds.mp ht.fst_nhds.snd_nhds 1).congr
    intro T
    simp [flow,evolve,momentum,hm,Marked.pairing]
  have hr := tendsto_nhds_unique (h.settles _ _).1 he
  obtain ⟨z,hz⟩ := (zero_section h).mpr ⟨hm,hr⟩
  have hy := (uniform_forward h).tendsto_at z
  rw [hz] at hy
  have hu : final y = final z := tendsto_nhds_unique ht hy
  have hv : y = z := Prod.ext (congrArg (fun p : Space => p.1.2 0) hu) (congrArg (fun p : Space => p.2) hu)
  exact hv.symm ▸ hz.symm

end
end Tidal.AtRest
