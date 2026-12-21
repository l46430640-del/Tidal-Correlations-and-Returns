import Tidal.Volterra.Terminal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {n : ℕ} {S : E → Trajectory F} {x : E} {w : Fin n → E}

theorem derivatives {ι : Type} {L : Filter ι} {p : ι → E} {v : ι → Fin n → E}
    {g : ι → E → F} {u : ι → unitInterval} (hS : ContDiffAt ℝ ∞ S x)
    (hp : Tendsto p L (𝓝 x)) (hv : Tendsto v L (𝓝 w)) (hu : Tendsto u L (𝓝 1))
    (hg : ∀ᶠ i in L, g i =ᶠ[𝓝 (p i)] atDate S (u i)) :
    Tendsto (fun i => iteratedFDeriv ℝ n (g i) (p i) (v i)) L
      (𝓝 (iteratedFDeriv ℝ n S x w 1)) := by
  have he' : (n : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
  have hn : ContDiffAt ℝ n S x := hS.of_le he'.le
  have ht := (hn.continuousAt_iteratedFDeriv (k := n) le_rfl).tendsto.comp hp
  apply ((ht.eval hv).eval hu).congr'
  filter_upwards [hg,hp.eventually (hn.eventually he'.ne)] with i hi h
  let e : Trajectory F →L[ℝ] F := ContinuousMap.evalCLM ℝ (u i)
  have he : g i =ᶠ[𝓝 (p i)] e ∘ S := hi
  rw [(he.iteratedFDeriv ℝ n).self_of_nhds,e.iteratedFDeriv_comp_left h le_rfl]
  rfl

def Jets (σ : ℝ → ℝ) (G : E → ℝ → F) (M : E → F) (x : E) :=
  ∃ S : E → Trajectory F, ContDiffAt ℝ ∞ S x ∧ ∀ᶠ y in 𝓝 x,
    EqOn (extend (S y) ∘ σ) (G y) (Ici 0) ∧ S y 1 = M y

/-- All derivatives converge locally uniformly, also in the tangent
vectors on which they are evaluated. -/
theorem jets {σ : ℝ → ℝ} {G : E → ℝ → F} {M : E → F} {K : Set (E × (Fin n → E))}
    (hs : Tendsto σ atTop (𝓝 1)) (hk : IsCompact K) (h : ∀ v ∈ K, Jets σ G M v.1) :
    TendstoUniformlyOn (fun t v => iteratedFDeriv ℝ n (fun y => G y t) v.1 v.2)
      (fun v => iteratedFDeriv ℝ n M v.1 v.2) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro v hv
  obtain ⟨S,hS,hg⟩ := h v hv
  let L := (atTop : Filter ℝ) ×ˢ 𝓝[K] v
  have ht : Tendsto Prod.fst L atTop := tendsto_fst
  have hy : Tendsto Prod.snd L (𝓝 v) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hx := hy.fst_nhds
  have hw := hy.snd_nhds
  have hu : Tendsto (fun p => projIcc 0 1 zero_le_one (σ p.1)) L (𝓝 (1 : unitInterval)) := by
    have he : projIcc (0:ℝ) 1 zero_le_one 1 = (1:unitInterval) := projIcc_val _ 1
    exact he ▸ ((continuous_projIcc.tendsto _).comp (hs.comp ht))
  have hb := derivatives (g := fun _ => M) hS hx hw
    (tendsto_const_nhds (x := (1:unitInterval)))
    ((hx.eventually hg.eventually_nhds).mono fun _ hi => hi.mono fun _ hh => hh.2.symm)
  have ha := derivatives (g := fun p y => G y p.1) hS hx hw hu (by
    filter_upwards [ht.eventually (eventually_ge_atTop 0),hx.eventually hg.eventually_nhds]
      with p hp hh
    exact hh.mono fun _ hr => (hr.1 hp).symm)
  exact (hb.prodMk_nhds ha).mono_right (nhds_le_uniformity _)

end
end Tidal.Volterra
