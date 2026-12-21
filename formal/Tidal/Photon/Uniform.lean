import Tidal.Photon.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {u : unitInterval} {K : Set Space}

def varies (F : unitInterval → ℝ → Space → Space) (p : Reading) := F p.1 p.2.1 p.2.2

theorem compact {F : unitInterval → ℝ → Space → Space} (hk : IsCompact K)
    (hc : ∀ z ∈ K, ContinuousAt (varies F) (u,a,z)) :
    TendstoUniformlyOn (fun p : unitInterval × ℝ => F p.1 p.2) (F u a) (𝓝 (u,a)) K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro z hz
  let L := 𝓝 (u,a) ×ˢ 𝓝[K] z
  have hp : Tendsto Prod.fst L (𝓝 (u,a)) := tendsto_fst
  have hy : Tendsto Prod.snd L (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hv := hc z hz
  have hi := hv.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hy))
  have hf := hv.tendsto.comp (hp.fst_nhds.prodMk_nhds (hp.snd_nhds.prodMk_nhds hy))
  exact (hi.prodMk_nhds hf).mono_right (nhds_le_uniformity _)

variable (h : Travel o l)

theorem forward_continuous (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) :
    ContinuousAt (varies (evolve h c)) (u,a,z) := by
  have hv : ContinuousAt (fun p : Reading => propagate h c p.2.1 p.2.2 p.1) (u,a,z) :=
    ((joint h c hz).comp (x := (u,a,z)) (f := Prod.snd) continuousAt_snd).eval continuousAt_fst
  have he : ∀ᶠ p : Reading in 𝓝 (u,a,z), p.2.2 ∈ alive p.2.1 :=
    (continuous_snd.tendsto (u,a,z)) (open_domain.mem_nhds hz)
  exact hv.congr (he.mono fun p hp => (live h c p.1 hp).symm)

theorem inverse_continuous (hz : z ∈ alive a) (hs : Simple o c l u a z) :
    ContinuousAt (varies (inverse h c)) (u,a,z) := by
  have hv := (continuous_history h hs).eval (continuousAt_const (y := (0:unitInterval)))
  have he : ∀ᶠ p : Reading in 𝓝 (u,a,z), p.2.2 ∈ alive p.2.1 :=
    (continuous_snd.tendsto (u,a,z)) (open_domain.mem_nhds hz)
  exact hv.congr (he.mono fun _ hp => (if_pos hp).symm)

theorem forward_uniform (c : ℝ) (u : unitInterval) (hk : IsCompact K)
    (hd : K ⊆ alive a) :
    TendstoUniformlyOn (fun p : unitInterval × ℝ => evolve h c p.1 p.2)
      (evolve h c u a) (𝓝 (u,a)) K :=
  compact hk fun _ hz => forward_continuous h c u (hd hz)

theorem inverse_uniform (hk : IsCompact K) (hd : K ⊆ alive a)
    (hs : ∀ z ∈ K, Simple o c l u a z) :
    TendstoUniformlyOn (fun p : unitInterval × ℝ => inverse h c p.1 p.2)
      (inverse h c u a) (𝓝 (u,a)) K :=
  compact hk fun _ hz => inverse_continuous h (hd hz) (hs _ hz)

end
end Tidal.Photon
