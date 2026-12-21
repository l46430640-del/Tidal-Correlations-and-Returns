import Tidal.CausalMap.Family

open Set Filter Topology Metric MeasureTheory
namespace Tidal.CausalMap
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica
open Pilot (Plane jump Deck)
open Liouville Transport
open Scattering (Space FinalGauge exists_gauge)
open Volterra (Exact Through Trajectory)
open Optical (Travel)
open Photon (alive)
open scoped Classical ContDiff
variable {s : Model} {r : Reference} {a b l t T : ℝ} {u : unitInterval}
  {g : FinalGauge r.o r.offset} {μ q : Plane} {z w : Space}

variable {E : Type} [UniformSpace E] [MeasureSpace E] {Ω : ℝ → Set E}
  {F G : Parameter → E → E} {p : Parameter} {x : E}

omit [MeasureSpace E] in
theorem on_compacts {K : Set E} (hk : IsCompact K)
    (hc : ∀ x ∈ K, ContinuousAt (Function.uncurry F) (p,x)) :
    TendstoUniformlyOn F (F p) (𝓝 p) K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro z hz
  let L := 𝓝 p ×ˢ 𝓝[K] z
  have hp : Tendsto Prod.fst L (𝓝 p) := tendsto_fst
  have hy : Tendsto Prod.snd L (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hv := hc z hz
  have hi := hv.tendsto.comp (tendsto_const_nhds.prodMk_nhds hy)
  have hf := hv.tendsto.comp (hp.prodMk_nhds hy)
  exact (hi.prodMk_nhds hf).mono_right (nhds_le_uniformity _)

theorem Family.uniform (h : Family Ω F G) {K : Set E} (hk : IsCompact K) (hd : K ⊆ Ω p.2) :
    TendstoUniformlyOn F (F p) (𝓝 p) K ∧ TendstoUniformlyOn G (G p) (𝓝 p) K :=
  ⟨on_compacts hk (fun _ hz => h.joint _ _ (hd hz)),
    on_compacts hk (fun _ hz => h.back _ _ (hd hz))⟩

theorem Family.limits (h : Family Ω F G) {K : Set E} (hk : IsCompact K) (hd : K ⊆ Ω 0)
    {f : ℝ → Parameter} (he : Tendsto f atTop (𝓝 (1,0))) :
    TendstoUniformlyOn (F ∘ f) (F (1,0)) atTop K ∧ TendstoUniformlyOn (G ∘ f) (G (1,0)) atTop K := by
  obtain ⟨hi,hj⟩ := h.uniform (p := (1,0)) hk hd
  exact ⟨fun U hu => he.eventually (hi U hu),fun U hu => he.eventually (hj U hu)⟩

end
end Tidal.CausalMap
