import Tidal.Zoom.Estimate
import Tidal.Poles.Blowup

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

/-! Fixed boxes eventually embed for every period lattice.
A lower bound on the projection of the lattice to the second
orbit coordinate is neither assumed nor needed. -/

open Axis

namespace Chart
variable (d : Chart) {b : ℝ}

theorem sizes (ht : d.o.a ≤ d.t) (ha : 1 ≤ d.o.amp d.t) :
    d.k₁ ≤ 3*d.R*d.H ∧ d.k₂ ≤ d.R ∧ |d.Q| ≤ |d.c|+3*d.o.h d.o.a := by
  have hh := d.o.hpos ht
  have hr := d.o.rpos ht
  have hR := root_pos (d.o.s d.t) d.θ
  have hφ := d.o.φpos ht
  have he : 0 ≤ d.o.e d.t := by unfold Orbit.e; positivity
  have hD : √(d.o.φ d.t) ≤ d.o.h d.t := sqrt_le_iff.mpr
    ⟨hh.le,by linarith only [d.o.constraint ht,he,sq_nonneg (d.o.h d.t-2*d.o.n d.t)]⟩
  have hu : d.k₂ = d.R*√(d.o.φ d.t)/d.H := by
    simp only [k₂,Ω,L,lapse,V,H,R]; field_simp
  have hv : d.k₁ = d.k₂*(d.R*cone (d.o.s d.t) d.θ) := by
    rw [hu,← root_sq]
    simp only [k₁,Ω,L,lapse,U,H,R]; field_simp
  have ck : d.k₂ ≤ d.R := by
    rw [hu,H,div_le_iff₀ hh]
    exact mul_le_mul_of_nonneg_left hD hr.le
  have hb : d.R*cone (d.o.s d.t) d.θ ≤ 3*d.H := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hh.le)
    rw [R,mul_pow,mul_pow]
    linarith only [Poles.cone_bound ht ha d.θ,d.o.e_lt ht,he]
  have hq : |d.o.p d.t*cos d.θ| ≤ d.o.h d.o.a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      ((d.o.p_lt ht).le.trans (d.o.h_le le_rfl ht))
  refine ⟨?_,ck,?_⟩
  · rw [hv,mul_comm (3:ℝ),mul_assoc]
    exact mul_le_mul ck hb (mul_pos hr (cone_pos ..)).le hr.le
  rw [Q,shear,abs_le]
  constructor <;> linarith only [(abs_le.mp hq).1,(abs_le.mp hq).2,
    neg_abs_le d.c,le_abs_self d.c,hh,d.o.h_le le_rfl ht]

end Chart

theorem ratio_zero (o : Orbit) :
    Tendsto (fun t => o.R t/o.h t) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp o.amplitude)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop o.a] with t ht using div_nonneg (o.rpos ht).le (o.hpos ht).le
  filter_upwards [eventually_ge_atTop o.a] with t ht
  have hr := o.rpos ht
  have hh := o.hpos ht
  have he : √(o.amp t) ≤ o.h t/o.R t := by
    rw [sqrt_le_iff,Orbit.amp,div_pow]
    exact ⟨by positivity,div_le_div_of_nonneg_right (o.e_lt ht).le (by positivity)⟩
  simpa only [one_div,inv_div] using! one_div_le_one_div_of_le (sqrt_pos.mpr (o.amp_pos ht)) he

end
end Tidal.Zoom
