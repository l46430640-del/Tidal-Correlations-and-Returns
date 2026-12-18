import Tidal.Scattering.Impulse

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

/-! A common connection at the zero-area end, without a horizon hypothesis. -/

variable {o : Orbit} {c t : ℝ}

theorem lapse_limit (o : Orbit) : Tendsto o.n atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds o.h_zero ?_ ?_
  · exact (eventually_ge_atTop o.a).mono fun _ ht => (o.npos ht).le
  exact (eventually_ge_atTop o.a).mono fun _ ht => (o.n_lt ht).le

theorem dwave (ht : o.a ≤ t) : HasDerivAt (waveA o) (o.p t*o.φ t) t :=
  primitive_deriv ((show ContinuousOn o.p (Ici o.a) from fun _ h =>
    (o.flow _ h).hp.continuousAt.continuousWithinAt).mul
    (fun _ h => (o.flow _ h).hφ.continuousAt.continuousWithinAt)) ht

structure FinalGauge (o : Orbit) (c : ℝ) where
  dc : ℝ
  wave : ℝ
  mean_end : Tendsto (meanA o c) atTop (𝓝 dc)
  wave_end : Tendsto (waveA o) atTop (𝓝 wave)

theorem exists_gauge (h0 : o.a = 0) (c : ℝ) : Nonempty (FinalGauge o c) := by
  obtain ⟨⟨l,_,hl⟩,_⟩ := potential (lapse_limit o) h0 c
  have hi := hl (tendsto_const_nhds (x := (0:ℝ)))
  have hj := hl (tendsto_const_nhds (x := π))
  refine ⟨⟨_,_,((hi.add hj).div_const 2).congr ?_,((hi.sub hj).div_const 2).congr ?_⟩⟩
  all_goals intro t; simp only [A₁,cos_zero,cos_pi]; ring

namespace FinalGauge
variable (g : FinalGauge o c)

def first (x : ℝ) := g.dc+g.wave*cos x

theorem wave_le (ht : o.a ≤ t) :
    |waveA o t-g.wave| ≤ 2*o.n t*o.h t := by
  have hn := ((lapse_limit o).const_mul 2).mul_const (o.h t)
  rw [mul_zero,zero_mul] at hn
  have he : ∀ u ≥ t, |waveA o t-waveA o u| ≤ 2*o.n t*o.h t-2*o.n u*o.h t := by
    intro u hu
    apply variation (g := fun v => 2*o.n v*o.h t) hu
    intro v hv
    have hs := ht.trans hv.1
    refine ⟨_,_,dwave hs,(((o.flow _ hs).hn).const_mul 2).mul_const (o.h t),?_⟩
    rw [abs_mul,abs_of_pos (o.φpos hs)]
    linarith only [mul_le_mul_of_nonneg_right
      ((o.p_lt hs).le.trans (o.h_le ht hv.1)) (o.φpos hs).le]
  simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds.sub g.wave_end).abs
    (tendsto_const_nhds.sub hn) ((eventually_ge_atTop t).mono he)

theorem tends (x : ℝ → ℝ) :
    Tendsto (fun t => A₁ o c t (x t)-g.first (x t)) atTop (𝓝 0) := by
  have hi := g.wave_end.sub_const g.wave
  rw [sub_self] at hi
  have hu : Tendsto (fun t => (waveA o t-g.wave)*cos (x t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have hv := hi.abs
    rw [abs_zero] at hv
    refine squeeze_zero (fun _ => abs_nonneg _) ?_ hv
    intro t
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hh := (g.mean_end.sub_const g.dc).add hu
  rw [sub_self,add_zero] at hh
  exact hh.congr fun t => by simp only [A₁,first]; ring

theorem moving {x : ℝ → ℝ} {v : ℝ} (ht : o.a ≤ t) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => A₁ o c s (x s)-g.first (x s))
      (-(shear o c t (x t))*o.φ t - (waveA o t-g.wave)*sin (x t)*v) t := by
  have hd := ((dA₁ ht c (x t)).sub_const (g.first (x t))).add
    (((dwave ht).sub_const g.wave).mul (hx.cos.sub_const (cos (x t))))
  convert! hd using 1
  · ext s; simp only [Pi.add_apply,Pi.mul_apply,A₁,first]; ring
  · ring

end FinalGauge

end
end Tidal.Scattering
