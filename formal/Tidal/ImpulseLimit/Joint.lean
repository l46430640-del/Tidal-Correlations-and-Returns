import Tidal.ImpulseLimit.Value
import Mathlib.Topology.UniformSpace.UniformApproximation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ImpulseLimit
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Scattering
open scoped Classical
variable {o : Orbit} {t u c m k : ℝ} {q : Plane} {z : Joint.Space}

theorem finite (ht : 0 ≤ t) : Continuous (sample t) :=
  (continuous_apply 1).comp (Joint.continuous 0 ht).snd.snd

theorem continuous_bound (ht : 0 ≤ t) : Continuous (bound t) := by
  have hh : Continuous State.h := by
    unfold State.h State.n State.φ State.j State.R
    fun_prop (disch := intros; positivity)
  have hr : Continuous State.R := by unfold State.R; fun_prop
  have hj := (Joint.continuous 0 ht).snd.fst
  have hg : Continuous (fun z : Joint.Space => gain (z.1 0)) := by unfold gain; fun_prop
  have hk : Continuous (fun z : Joint.Space => 2*|z.1 1|) := by fun_prop
  have hm : Continuous (fun z : Joint.Space => 6*|z.1 0|) := by fun_prop
  exact (((hg.mul (hr.comp hj)).add hk).add (hm.mul (hh.comp hj))).mul (hh.comp hj)

theorem decreasing (ha : active z) (ht : 0 ≤ t) (hu : t ≤ u) :
    bound u z ≤ bound t z := by
  obtain ⟨o,h₀,hz⟩ := Flux.exists_orbit ha
  have hv := h₀.le.trans ht
  have hR := o.R_le hv hu
  have hH := o.h_le hv hu
  have := o.hpos hv
  have := o.hpos (hv.trans hu)
  have := o.rpos hv
  rw [amount_eq h₀ hz ht,amount_eq h₀ hz (ht.trans hu)]
  unfold amount gain
  gcongr

theorem decays (ha : active z) : Tendsto (fun t => bound t z) atTop (𝓝 0) := by
  obtain ⟨o,h₀,hz⟩ := Flux.exists_orbit ha
  have hi := ((((vanishes_R o).const_mul (gain (z.1 0))).add_const
    (2*|z.1 1|)).add (o.h_zero.const_mul (6*|z.1 0|))).mul o.h_zero
  rw [mul_zero] at hi
  exact hi.congr' ((eventually_ge_atTop 0).mono fun _ ht => (amount_eq h₀ hz ht).symm)

/-- Vary the spacetime and launch together, without any optical length hypothesis. -/
theorem approximation : TendstoLocallyUniformlyOn sample value atTop {z | active z} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop 0).and ((decays hz).eventually_lt_const hε)).exists
  refine ⟨{p | active p} ∩ {p | bound t p < ε},inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((continuous_bound ht).continuousAt.eventually
      (gt_mem_nhds he))),?_⟩
  filter_upwards [eventually_ge_atTop t] with u hu p hp
  rw [dist_comm,Real.dist_eq]
  exact ((error hp.1 (ht.trans hu)).trans (decreasing hp.1 ht hu)).trans_lt hp.2

theorem continuous : ContinuousOn value {z | active z} :=
  approximation.continuousOn ((eventually_ge_atTop 0).mono fun _ ht =>
    (finite ht).continuousOn).frequently

end
end Tidal.ImpulseLimit
