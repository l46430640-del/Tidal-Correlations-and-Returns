import Tidal.Photon.Compact

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {K U : Set Plane} {μ q : Plane} {u : unitInterval} (h : Travel o l)

theorem lift_final (c : ℝ) (u : unitInterval) (hq : q ∈ sector a μ) :
    ∃ X : Film, (a,X) ∈ tracks o c l ∧ (X 0).1 = (μ,q) ∧
      X u = ((μ,sheet h c u a μ q),0) := by
  let z : Space := ((μ,q),-(evolve h c u a ((μ,q),0)).2)
  have hz : z ∈ alive a := hq
  refine ⟨_,propagates h c a z,by rw [initial],?_⟩
  change send h c u a z = _
  rw [← live h c u hz]
  refine Prod.ext (Prod.ext (projection h c u a z) (sheet_value h c u a z)) ?_
  exact (triangular h c u a z).2.trans (neg_add_cancel _)

theorem forward (hk : IsCompact K) (ho : IsOpen U) (hd : K ⊆ sector 0 μ)
    (hf : MapsTo (sheet h c u 0 μ) K U) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), MapsTo (sheet h c u b μ) K U := by
  have ht := tube (c := c) (μ := μ) (u := 0) (v := u) h hk ho (fun X hx he hq => by
    have hz : X 0 ∈ alive 0 := by
      have hl : (X 0).1.2 ∈ sector 0 (X 0).1.1 := he.symm ▸ hd hq
      exact hl
    rw [slice_track h hx hz u,he]
    exact hf hq)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb ha q hq
  obtain ⟨X,hx,he,hy⟩ := lift_sheet h c u (show q ∈ sector b μ from .inl ha)
  rw [← hy]
  exact hb X hx (by rw [he]) (by rw [he]; exact hq) (by rw [he])

theorem backward (hk : IsCompact K) (ho : IsOpen U) (hd : K ⊆ sector 0 μ)
    (hf : sheet h c u 0 μ ⁻¹' K ⊆ U) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), sheet h c u b μ ⁻¹' K ⊆ U := by
  have ht := tube (c := c) (μ := μ) (u := u) (v := 0) h hk ho (fun X hx he hq => by
    have hl : (X u).1.2 ∈ sector 0 (X u).1.1 := he.symm ▸ hd hq
    have hz := invariant h hx u 0 hl
    rw [slice_track h hx hz u,all_momenta h hx 0 u,he] at hq
    exact hf hq)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb ha q hq
  obtain ⟨X,hx,he,hy⟩ := lift_final h c u (show q ∈ sector b μ from .inl ha)
  have hh := hb X hx (by rw [hy]) (by rw [hy]; exact hq) (by rw [hy])
  rwa [he] at hh

end
end Tidal.Photon
