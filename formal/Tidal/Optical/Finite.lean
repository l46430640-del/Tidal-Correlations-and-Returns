import Tidal.Optical.Schedule

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

def squeeze (T t : ℝ) := T*(1-exp (-t))

theorem finite_schedule {T : ℝ} (ht : 0 < T) :
    Schedule (squeeze T) (fun t => T*exp (-t)) ∧ Tendsto (squeeze T) atTop (𝓝 T) := by
  have hh := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_sub 1
  refine ⟨⟨by simp [squeeze],?_,?_,by fun_prop,fun t _ => mul_pos ht (exp_pos _)⟩,
    by simpa [show squeeze T = fun t => T*(1-exp (-t)) from rfl,Function.comp_def] using hh.const_mul T⟩
  · intro t hs
    exact mul_nonneg ht.le (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hs)))
  intro t _
  simpa [show squeeze T = fun t => T*(1-exp (-t)) from rfl] using ((((hasDerivAt_id' t).neg.exp).const_sub 1).const_mul T)

theorem finite (h0 : o.a = 0) (ht : 0 ≤ t) (c : ℝ) (z : Space) :
    Exact form (fun y => phase o c y t) (fun y => time o c y t) z := by
  rcases ht.eq_or_lt with e|ht
  · subst t
    simp_rw [launched h0,show ∀ y, time o c y 0 = 0 by
      intro y; simp [time,proper,primitive]]
    have hid : HasFDerivAt (fun y => y) (ContinuousLinearMap.id ℝ Space) z := hasFDerivAt_id z
    refine ⟨contDiffAt_id,contDiffAt_const,?_,?_⟩
    · intro v
      rw [(hasFDerivAt_const _ _).fderiv,hid.fderiv]
      simp
    intro v w
    rw [hid.fderiv]
    rfl
  obtain ⟨j,hs⟩ := finite_schedule ht
  have hl : 0 < horizon o t := by
    have he := strict h0 self_mem_Ici (mem_Ici.mpr ht.le) ht
    simpa [show horizon o 0 = 0 by simp [horizon,primitive]] using he
  have hc := clock h0 j hl ((dhorizon h0 ht.le).continuousAt.tendsto.comp hs)
  have ha := continuous_profile (h0.le.trans ht.le) c (continuousAt_const (y := horizon o t))
  have hr : o.R t / horizon o t * horizon o t = o.R t := div_mul_cancel₀ _ hl.ne'
  exact ((evolution h0 j hl c).terminal hc (ha.tendsto.comp hs)
    (fun y => (dphase h0 ht.le c y hr).continuousAt.tendsto.comp hs)
    (fun y => (dtime h0 ht.le c y hr).continuousAt.tendsto.comp hs)
    (inside h0 ht.le c (horizon o t) z)).2

end
end Tidal.Optical
