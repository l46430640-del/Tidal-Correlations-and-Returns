import Tidal.Photon.Weight

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

def sky (o : Orbit) (c l a t : ℝ) := weight a (profile o c t l)

theorem weight_abs (a : ℝ) (v : Background) : weight |a| v = weight a v := by
  ext i; simp [weight,sq_abs]

theorem sky_limit (a l : ℝ) (g : FinalGauge o c) :
    Tendsto (sky o c l a) atTop (𝓝 (last g l)) := by
  rw [← weighted_last a g l]
  exact (continuous_weight.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (profile_limit g l))

theorem continuous_sky (ht : o.a ≤ t) (c l a : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => sky o c l p.1 p.2) (a,t) :=
  by
    have hc : ContinuousAt (fun s => profile o c s l) t :=
      continuous_profile ht c (continuousAt_const (y := l))
    have hh : ContinuousAt (fun p : ℝ × ℝ => (p.1,profile o c p.2 l)) (a,t) :=
      continuousAt_fst.prodMk_nhds (hc.comp (f := Prod.snd) (x := (a,t)) continuousAt_snd)
    exact continuous_weight.continuousAt.comp hh

theorem bright (ht : o.a ≤ t) (c l : ℝ) (hz : z ∈ alive a) :
    (sky o c l a t,z) ∈ regular := by
  let v : Point := (sky o c l a t,z)
  have hF : 0 < height v := by
    have hh := F_pos (z.1.2 0) (back_good ht)
    rw [Sky.F_eq] at hh
    exact hh
  have hp := o.φpos ht
  have hr := o.rpos ht
  change 0 < Optical.transverse v ^ 2 + o.φ t * (a^2 * o.R t * height v +
    (z.1.1 0 * height v)^2 + Optical.residual v ^ 2)
  by_cases hm : z.1.1 0 = 0
  · by_cases hk : z.1.1 1 = 0
    · have he : z.1.1 = 0 := by ext i; fin_cases i; exact hm; exact hk
      have e : Optical.transverse v = z.1.2 1 := by
        simp [Optical.transverse,v,hm,hk]
      rw [e]
      rcases hz with ha | h | h
      · have := sq_pos_of_ne_zero ha
        positivity
      · exact (h he).elim
      have := sq_pos_of_ne_zero h
      positivity
    have e : Optical.residual v = z.1.1 1 := by simp [Optical.residual,v,hm]
    rw [e]
    have := sq_pos_of_ne_zero hk
    positivity
  have := sq_pos_of_ne_zero (mul_ne_zero hm hF.ne')
  positivity

theorem massive (h₀ : o.a = 0) (ht : 0 ≤ t) (ha : a ≠ 0) (c : ℝ) (z : Space)
    {r : ℝ} (hr : r*l = o.R t) :
    HasDerivAt (fun s => scale |a| (Optical.phase o c z s))
      (r • field (sky o c l a t,scale |a| (Optical.phase o c z t))) t := by
  have h := (dilation |a|).hasFDerivAt.comp_hasDerivAt t (dphase h₀ ht c z hr)
  rw [map_smul,← vector_scale (abs_pos.mpr ha),rescale,weight_abs] at h
  exact h

end
end Tidal.Photon
