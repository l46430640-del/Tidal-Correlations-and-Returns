import Tidal.Still.Reverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
def launch (o : Orbit) (a : Mark) (z : ℝ) :=
  limUnder atTop fun t => reverse o a t z

variable (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0)
include h0 hm hk

theorem lands (z : ℝ) : Lands o a z (launch o a z) := by
  obtain ⟨q,hq,_⟩ := prescribe h0 hm hk z
  have h := reverse_tracks h0 hm hk
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id) (tendsto_const_nhds (x := z))
  unfold launch
  rw [(h.tendsto hq h0 hm hk).limUnder_eq]
  exact hq

theorem launch_iff : launch o a z = q ↔ Lands o a z q :=
  ⟨fun he => he ▸ lands h0 hm hk z,fun hq => (lands h0 hm hk z).unique hq h0 hm hk⟩

theorem continuous : Continuous (launch o a) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have h : Tracks o a z (launch o a) (𝓝 z) :=
    varies (tendsto_id (α := ℝ)) fun _ ht =>
      .of_forall fun u => (lands h0 hm hk u).near h0 hm hk ht
  exact h.tendsto (lands h0 hm hk z) h0 hm hk

theorem compact_reverse : TendstoLocallyUniformly (reverse o a) (launch o a) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro z
  have hf : Tendsto (fun y : ℝ × ℝ => reverse o a y.1 y.2) (atTop ×ˢ 𝓝 z) (𝓝 (launch o a z)) :=
    (reverse_tracks h0 hm hk tendsto_fst tendsto_snd).tendsto (lands h0 hm hk z) h0 hm hk
  exact ((((continuous h0 hm hk).tendsto z).comp tendsto_snd).prodMk_nhds hf).mono_right
    (nhds_le_uniformity _)

theorem uniform : TendstoUniformly (fun t z => path o a (launch o a z) t) target atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  have hi := (vanishes o).const_mul 256
  rw [mul_zero] at hi
  filter_upwards [is_late o,hi.eventually (gt_mem_nhds he)] with t ht hu z
  rw [dist_comm]
  exact ((lands h0 hm hk z).near h0 hm hk ht).trans_lt hu

end
end Tidal.Still
