import Tidal.Scattering.Cyclic

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

variable {o : Orbit} {K : ℝ}

private theorem continuous_end (h : Terminal o) {f : Launch → ℝ → ℝ}
    (hf : ∀ z t, 0 ≤ t → ContinuousAt (f z) t)
    (hc : ∀ t ≥ 0, Continuous fun z => f z t) (hb : ∀ z t, 0 ≤ t → |f z t| ≤ K*o.R t) :
    ∃ g : Launch → ℝ, Continuous g ∧ ∀ z, Tendsto (primitive 0 (f z)) atTop (𝓝 (g z)) := by
  obtain ⟨l,hl⟩ := h.light
  have ht (z : Launch) := h.bound hl (K := K) (f := primitive 0 (f z)) fun _ hs =>
    ⟨_,primitive_deriv (fun _ hu => (hf z _ hu).continuousWithinAt) hs,hb z _ hs⟩
  choose g hg he using ht
  have ha : TendstoUniformly (fun t z => primitive 0 (f z) t) g atTop := by
    have h₁ := (hl.const_sub l).const_mul K
    rw [sub_self,mul_zero] at h₁
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [h₁.eventually_lt_const hε,eventually_ge_atTop (0:ℝ)] with t ht hs z
    rw [dist_comm,Real.dist_eq]
    exact (he z t hs).trans_lt ht
  refine ⟨g,ha.continuous (Eventually.of_forall fun t => ?_).frequently,hg⟩
  have hr : Continuous (fun t : ℝ => K*o.R (max 0 t)) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun _ =>
      (o.flow _ (h.zero.le.trans (le_max_left ..))).hR.continuousAt.comp
        (continuous_const.max continuous_id).continuousAt)
  refine intervalIntegral.continuous_of_dominated_interval
    (F := fun z s => f z (max 0 s)) (fun z => ?_) (fun z => .of_forall fun s _ => ?_)
    (hr.intervalIntegrable _ _) (.of_forall fun _ _ => hc _ (le_max_left ..))
  · exact (continuous_iff_continuousAt.mpr fun t =>
      (hf z _ (le_max_left ..)).comp (continuous_const.max continuous_id).continuousAt).aestronglyMeasurable
  rw [Real.norm_eq_abs]
  exact hb _ _ (le_max_left ..)

theorem translations (h : Terminal o) (c : ℝ) :
    ∃ g : Launch → Plane, Continuous g ∧ ∀ z,
      Tendsto (X o c (marks o c z) (ray o c z)) atTop (𝓝 (g z 0)) ∧
      Tendsto (Y o (marks o c z) (ray o c z)) atTop (𝓝 (g z 1)) := by
  have hv (z : Launch) : Geodesic o (angle o c z) (u o c z) := (flies h.zero (marks o c z) z.2).projects
  obtain ⟨x,hx,h1⟩ := continuous_end h (f := fun z => firstRate o c (angle o c z) (u o c z))
    (fun z _ ht => (hv z).cyclic ht c) (fun _ ht => (speeds h.zero ht c).1)
    (fun z _ ht => (cyclic_le (hv z) ht c).1)
  obtain ⟨y,hy,h2⟩ := continuous_end h (f := fun z => secondRate o (angle o c z) (u o c z))
    (fun z _ ht => (hv z).planar ht) (fun _ ht => (speeds h.zero ht c).2)
    (fun z _ ht => (cyclic_le (hv z) ht c).2)
  refine ⟨fun z => ![x z,y z],continuous_pi fun i => ?_,fun z => ⟨h1 z,h2 z⟩⟩
  fin_cases i
  · exact hx
  exact hy

end
end Tidal.Scattering
