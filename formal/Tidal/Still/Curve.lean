import Tidal.Still.Periodic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
variable (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0)
include h0 hm hk

theorem range : Set.range (launch o a) =
    {q | Tendsto (fun t => path o a q t 1) atTop (𝓝 0)} := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact tendsto_pi_nhds.mp (lands h0 hm hk z) 1
  intro hq
  obtain ⟨z,hz⟩ := converges (flies h0 a q) hm hk hq
  exact ⟨z,(launch_iff h0 hm hk).mpr hz⟩

theorem injective : Function.Injective (launch o a) := by
  intro x y he
  have hh : Lands o a y (launch o a x) := by rw [he];exact lands h0 hm hk y
  exact congrFun (tendsto_nhds_unique (lands h0 hm hk x) hh) 0

theorem proper : IsProperMap (launch o a) := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨continuous h0 hm hk,?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := Plane),← tendsto_norm_atTop_iff_cobounded]
  obtain ⟨t,ht⟩ := (is_late o).exists
  obtain ⟨B,hB⟩ := finite_drift a (State.chart o 0) ht.nonneg
  refine tendsto_atTop_mono ?_ (tendsto_atTop_add_const_right _ (-(B+256*width o t))
    tendsto_norm_cocompact_atTop)
  intro z
  have h1 := (lands h0 hm hk z).near h0 hm hk ht
  have h2 : dist (path o a (launch o a z) t) (launch o a z) ≤ B := by
    rw [dist_eq_norm]
    exact hB _
  have h3 := (dist_triangle (launch o a z) _ (target z)).trans
    (add_le_add ((dist_comm ..).le.trans h2) h1)
  rw [dist_comm,dist_eq_norm] at h3
  have hz : ‖z‖ ≤ ‖target z‖ := norm_le_pi_norm (target z) 0
  linarith only [hz,h3,norm_sub_norm_le (target z) (launch o a z)]

theorem embedding : IsClosedEmbedding (launch o a) :=
  IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨continuous h0 hm hk,injective h0 hm hk,(proper h0 hm hk).isClosedMap⟩

end
end Tidal.Still
