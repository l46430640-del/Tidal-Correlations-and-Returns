import Tidal.Photon.Sheets

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {K U : Set Plane} {μ : Plane} {u v : unitInterval} (h : Travel o l)
include h

/-- A compact set of transverse data and one cyclic representative suffice.
The order of the two times is immaterial. -/
theorem tube (hk : IsCompact K) (ho : IsOpen U)
    (hf : ∀ X : Film, (0,X) ∈ tracks o c l → (X u).1.1 = μ → (X u).1.2 ∈ K →
      (X v).1.2 ∈ U) :
    ∀ᶠ b in 𝓝 (0:ℝ), ∀ X : Film, (b,X) ∈ tracks o c l →
      (X u).1.1 = μ → (X u).1.2 ∈ K → (X u).2 = 0 → (X v).1.2 ∈ U := by
  let E := fun q : Plane => ((μ,q),(0:Plane))
  have hc : IsCompact ({u} ×ˢ closedBall (0:ℝ) 1 ×ˢ (E '' K)) :=
    isCompact_singleton.prod ((isCompact_closedBall _ _).prod (hk.image (by unfold E; fun_prop)))
  let P := fun q : Scene o c l => (q.2.val.2 v).1.2
  let A := fun q : Scene o c l => q.2.val.1
  have bad := (((proper h c).isCompact_preimage hc).inter_right
    (ho.isClosed_compl.preimage (show Continuous P by unfold P; fun_prop))).image
      (show Continuous A by unfold A; fun_prop)
  have hn : (0:ℝ) ∉ A '' (observe o c l ⁻¹' ({u} ×ˢ closedBall (0:ℝ) 1 ×ˢ (E '' K)) ∩ P ⁻¹' Uᶜ) := by
    rintro ⟨⟨w,⟨⟨b,X⟩,hx⟩⟩,⟨⟨hw,_,q,hq,he⟩,hp⟩,hb⟩
    change w = u at hw
    change b = 0 at hb
    subst w b
    change E q = X u at he
    exact hp (hf X hx (by rw [← he]) (by rw [← he]; exact hq))
  filter_upwards [bad.isClosed.isOpen_compl.mem_nhds hn,closedBall_mem_nhds (0:ℝ) one_pos]
    with b hb hd X hx he hz hw
  by_contra ht
  refine hb ⟨(u,⟨(b,X),hx⟩),⟨⟨rfl,hd,(X u).1.2,hz,?_⟩,ht⟩,rfl⟩
  change E (X u).1.2 = X u
  exact Prod.ext (Prod.ext he.symm rfl) hw.symm

end
end Tidal.Photon
