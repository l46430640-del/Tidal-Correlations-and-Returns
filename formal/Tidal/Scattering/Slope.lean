import Tidal.Scattering.Memory

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

variable {o : Orbit} {c l m k t : ℝ} {p : ℝ → Plane}

theorem area_bound (h0 : o.a = 0) (hl : Tendsto (horizon o) atTop (𝓝 l)) (ht : 0 ≤ t) :
    o.R t ≤ o.n t*(l-horizon o t) := by
  have hs := h0.le.trans ht
  have he : ∀ u ≥ t, o.R t-o.R u ≤ o.n t*(horizon o u-horizon o t) := by
    intro u hu
    have hi := deriv_compare (f := fun v => -o.R v) (g := fun v => o.n t*horizon o v) hu
      fun v hv => by
        have hu' := ht.trans hv.1
        have hr := h0.le.trans hu'
        refine ⟨_,_,(o.flow _ hr).hR.neg,(dhorizon h0 hu').const_mul _,?_⟩
        linarith only [mul_le_mul_of_nonneg_right (o.n_le hs hv.1) (o.rpos hr).le]
    linarith only [hi]
  simpa using le_of_tendsto_of_tendsto ((vanishes_R o).const_sub (o.R t))
    ((hl.sub_const (horizon o t)).const_mul (o.n t)) ((eventually_ge_atTop t).mono he)

theorem first_order (hl : Tendsto (horizon o) atTop (𝓝 l))
    (hp : Flight o (mark o c m k) p) :
    ∃ r, Tendsto (fun t => p t 1) atTop (𝓝 r) ∧
      Tendsto (fun t => (p t 1-r)/(2*o.n t)) atTop (𝓝 (k-offset o c*m)) := by
  obtain ⟨g⟩ := exists_gauge hp.zero c
  obtain ⟨r,hr,he⟩ := g.kick hp
  have hu := (((hl.const_sub l).const_mul (gain m)).add_const (6*|m|)).mul o.h_zero
  rw [mul_zero] at hu
  refine ⟨r,hr,?_⟩
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hs := hp.zero.le.trans ht
  have hn := o.npos hs
  have hh := o.hpos hs
  obtain ⟨hb,hc⟩ := g.memory_bounds hs (p t 0)
  have hq : |m*g.memory t (p t 0)| ≤ |m| *(6*o.n t*o.h t) := by
    rw [abs_mul,abs_of_nonneg ((by positivity : 0 ≤ 3/2*o.n t^2).trans hb)]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hg : 0 < gain m := by unfold gain; positivity
  have hi := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (area_bound hp.zero hl ht) hh.le) hg.le
  have ht' := abs_le.mp (he t ht)
  have hf := abs_le.mp hq
  rw [Real.norm_eq_abs,div_sub' (by positivity : 2*o.n t ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < 2*o.n t),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [ht',hf,hi,mul_pos hg (mul_pos (o.rpos hs) hh),
    mul_nonneg (abs_nonneg m) (mul_pos hn hh).le]

end
end Tidal.Scattering
