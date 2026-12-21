import Tidal.Returns.Coefficient

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

open Replica
open Landing (clock)
variable {t u B β q : ℝ} {f : ℝ → State}

variable {d ε : ℝ} {w : Orbit}

theorem shifted_energy (d : ℝ) (x : State) :
    energy (Ribbon.shift d x) = exp (-d)^2*energy x := by
  unfold energy j
  rw [Ribbon.area]
  change (exp (-d)*x 2)^2+(exp (-d)*R x*sinh (x 1))^2 = _
  ring

structure Change (o w : Orbit) (d : ℝ) : Prop where
  old : o.a = 0
  start : w.a = 0
  charted : ∀ t ≥ 0, chart w t = Ribbon.shift d (chart o (exp (-d)*t))

theorem change (ho : o.a = 0) (d : ℝ) : ∃ w, Change o w d := by
  have ha : Flux.Active (Ribbon.shift d (chart o 0)) := by
    change 0 < energy _
    rw [shifted_energy]
    exact mul_pos (by positivity) (Flux.active_chart ho le_rfl)
  obtain ⟨w,hw,he⟩ := Flux.exists_orbit ha
  refine ⟨w,ho,hw,fun t ht => ?_⟩
  rw [← Flux.path hw he ht,Ribbon.action d ht,
    Flux.path ho (rfl : chart o 0 = _) (mul_nonneg (exp_pos _).le ht)]

theorem Change.time (h : Change o w d) (ht : 0 ≤ t) :
    w.T t = o.T (exp (-d)*t)+d := congrFun (h.charted t ht) 0

theorem Change.scales (h : Change o w d) (ht : 0 ≤ t) :
    let u := exp (-d)*t
    w.R t = exp (-d)*o.R u ∧ w.n t = exp (-d)*o.n u ∧ w.p t = exp (-d)*o.p u ∧
    w.e t = exp (-d)^2*o.e u ∧ w.amp t = o.amp u := by
  have hu := h.old.le.trans (mul_nonneg (exp_pos (-d)).le ht)
  have hw := h.start.le.trans ht
  have hr : w.R t = exp (-d)*o.R (exp (-d)*t) := by
    rw [← w.area_eq hw,h.time ht,neg_add,exp_add,o.area_eq hu,mul_comm]
  have hv : w.e t = exp (-d)^2*o.e (exp (-d)*t) := by
    rw [← chart_energy hw,h.charted _ ht,shifted_energy,chart_energy hu]
  refine ⟨hr,?_,congrFun (h.charted t ht) 2,hv,?_⟩
  · rw [← Flux.chart_n hw,h.charted _ ht,Ribbon.lapse,Flux.chart_n hu]
  rw [Orbit.amp,hr,hv,mul_pow,mul_div_mul_left _ _ (by positivity)]
  rfl

theorem Change.work (h : Change o w d) (ht : 0 ≤ t) (β : ℝ) :
    Kinetic.work w β 0 t = exp (-d)^2*Kinetic.work o β 0 (exp (-d)*t) := by
  let scale := fun z => exp (-d)*z
  have hc : Continuous scale := continuous_const.mul continuous_id
  have hd (z : ℝ) : HasDerivAt scale (exp (-d)) z := by
    simpa using (hasDerivAt_id' z).const_mul (exp (-d))
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := t) (f := scale) (g := Kinetic.density o β) (f' := fun _ => exp (-d))
    hc.continuousOn (fun z _ => hd z) (fun _ _ => (exp_pos _).le)
  rw [show scale 0 = 0 from mul_zero _] at he
  rw [Kinetic.work,Kinetic.work,← show scale t = exp (-d)*t from rfl,← he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le ht] at hz
  obtain ⟨_,hn,hp,hv,_⟩ := h.scales hz.1
  simp only [Function.comp_apply,scale,Kinetic.density,hn,hp,hv]
  ring

end
end Tidal.Returns
